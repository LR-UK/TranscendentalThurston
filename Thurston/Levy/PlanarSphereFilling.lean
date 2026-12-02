module

public import Thurston.Levy.PlanarCoreUnion
public import Thurston.Topology.JordanExteriorDisc
public import Thurston.Topology.DiscFillingHomeomorphism

@[expose] public section

/-! # The sphere is a closed disc filling of a planar bordered core -/

open Set Function Metric Topology Filter TauCeti
noncomputable section

namespace Thurston

/-- The exterior disc through infinity and the inner Jordan discs
cap the planar bordered core inside the sphere. -/
theorem exists_planar_core_sphere_filling
    {I : Type*} [Finite I] {K : Set ℂ} (C : I → Set ℂ) (i : I)
    (hK : IsCompact K) (hne : (interior K).Nonempty)
    (hJ : ∀ j, IsJordanCurve (C j))
    (hFront : frontier K = ⋃ j, C j)
    (hsep : Pairwise fun j k => Disjoint (C j) (C k))
    (hside : ∀ j x, x ∈ C j → ∃ W ∈ 𝓝 x, IsPreconnected (W \ K))
    (hOuter : K ⊆ filledHull (C i))
    (hOut : ∀ j, j ≠ i → Disjoint (filledHull (C j) \ C j) K)
    (hdisj : ∀ j k, j ≠ i → k ≠ i → j ≠ k →
      Disjoint (filledHull (C j)) (filledHull (C k))) :
    ∃ F : ClosedDiscFilling I (OnePoint ℂ) (OnePoint.some '' K),
      ∀ j, F.boundary j = OnePoint.some '' C j := by
  classical
  let R := filledHull (C i) \ C i
  let D (j : I) : Set (OnePoint ℂ) :=
    if j = i then (OnePoint.some '' R)ᶜ else OnePoint.some '' filledHull (C j)
  have hC (j : I) : C j ⊆ K := by
    have hF : C j ⊆ frontier K := by rw [hFront]; exact subset_iUnion C j
    exact hF.trans hK.isClosed.frontier_subset
  obtain ⟨hIn, hUnion⟩ := union_inner_caps_eq_outer_disc C i hK.isClosed hne hJ hFront hsep hside hOuter hOut
  have hChart (j : I) :
      ∃ e : ℂ → OnePoint ℂ, Continuous e ∧ Injective e ∧
        e '' closedBall 0 1 = D j ∧ e '' sphere 0 1 = OnePoint.some '' C j := by
    by_cases hj : j = i
    · subst j
      obtain ⟨e, hc, hi, hCd, hS⟩ := exists_closed_exterior_jordan_disc (hJ i)
      exact ⟨e, hc, hi, by simpa [D, R] using hCd, hS⟩
    · obtain ⟨e, heS, -, heC⟩ := (hJ j).exists_homeomorph_image_sphere
      let φ := OnePoint.some ∘ e
      have hImg (Q : Set ℂ) : φ '' Q = OnePoint.some '' (e '' Q) := by
        change (fun z => OnePoint.some (e z)) '' Q = _
        exact (Set.image_image OnePoint.some (e : ℂ → ℂ) Q).symm
      exact ⟨φ, OnePoint.continuous_coe.comp e.continuous, OnePoint.coe_injective.comp e.injective,
        by rw [hImg, heC]; simp [D, hj], by rw [hImg, heS]⟩
  choose e hc heI heD heS using hChart
  have hDdisj : Pairwise fun j k => Disjoint (D j) (D k) := by
    intro j k hjk
    by_cases hj : j = i
    · subst j
      have hk : k ≠ i := hjk.symm
      rw [show D i = (OnePoint.some '' R)ᶜ by simp [D],
        show D k = OnePoint.some '' filledHull (C k) by simp [D, hk]]
      exact Set.disjoint_left.2 fun _ hx hy => hx (image_mono (hIn k hk) hy)
    · by_cases hk : k = i
      · subst k
        rw [show D i = (OnePoint.some '' R)ᶜ by simp [D],
          show D j = OnePoint.some '' filledHull (C j) by simp [D, hj]]
        exact Set.disjoint_left.2 fun _ hx hy => hy (image_mono (hIn j hj) hx)
      · rw [show D j = OnePoint.some '' filledHull (C j) by simp [D, hj],
          show D k = OnePoint.some '' filledHull (C k) by simp [D, hk]]
        apply Set.disjoint_left.2
        rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
        exact Set.disjoint_left.1 (hdisj j k hj hk hjk) hx (OnePoint.coe_injective hxy ▸ hy)
  have hDover (j : I) : OnePoint.some '' K ∩ D j = OnePoint.some '' C j := by
    by_cases hj : j = i
    · subst j
      rw [show D i = (OnePoint.some '' R)ᶜ by simp [D]]
      apply subset_antisymm
      · rintro _ ⟨⟨x, hx, rfl⟩, hn⟩
        by_contra h
        exact hn (mem_image_of_mem _ (show x ∈ R from ⟨hOuter hx, fun hxC => h ⟨x, hxC, rfl⟩⟩))
      · rintro _ ⟨x, hx, rfl⟩
        refine ⟨mem_image_of_mem _ (hC i hx), ?_⟩
        rintro ⟨y, hy, hxy⟩
        exact hy.2 ((OnePoint.coe_injective hxy).symm ▸ hx)
    · rw [show D j = OnePoint.some '' filledHull (C j) by simp [D, hj]]
      apply subset_antisymm
      · rintro _ ⟨⟨x, hx, rfl⟩, y, hy, heq⟩
        have hxD : x ∈ filledHull (C j) := OnePoint.coe_injective heq ▸ hy
        by_contra h
        exact Set.disjoint_left.1 (hOut j hj) ⟨hxD, fun hxC => h ⟨x, hxC, rfl⟩⟩ hx
      · rintro _ ⟨x, hx, rfl⟩
        exact ⟨mem_image_of_mem _ (hC j hx), mem_image_of_mem _ (subset_filledHull hx)⟩
  have hFull : OnePoint.some '' K ∪ ⋃ j, D j = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ OnePoint.some '' R
    · obtain ⟨z, hz, rfl⟩ := hx
      have hh : z ∈ K ∪ ⋃ j : {j : I // j ≠ i}, filledHull (C j) := hUnion.symm ▸ hz.1
      rcases hh with hk | hd
      · exact Or.inl (mem_image_of_mem _ hk)
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hd
        exact Or.inr (mem_iUnion.2 ⟨j, by simpa [D, j.2] using mem_image_of_mem OnePoint.some hj⟩)
    · exact Or.inr (mem_iUnion.2 ⟨i, by simpa [D] using hx⟩)
  let F : ClosedDiscFilling I (OnePoint ℂ) (OnePoint.some '' K) :=
    { chart := e
      continuous := fun j => (hc j).continuousOn
      injective_disc := fun j => (heI j).injOn
      core_closed := (hK.image OnePoint.continuous_coe).isClosed
      disjoint_discs := fun i j hij => by
        change Disjoint (e i '' closedBall (0 : ℂ) 1) (e j '' closedBall (0 : ℂ) 1)
        rw [heD i, heD j]
        exact hDdisj hij
      overlap := fun j => by rw [heD, heS]; exact hDover j
      cover := by rw [show (fun j => e j '' closedBall (0 : ℂ) 1) = D from funext heD]; exact hFull }
  exact ⟨F, heS⟩

end Thurston
