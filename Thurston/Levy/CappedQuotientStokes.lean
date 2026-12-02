module

public import Thurston.Levy.CappedQuotientSmooth
public import Thurston.Levy.CappedReferenceDivisorSums
public import Thurston.Levy.RoundCoordinateDivisorWinding
public import Thurston.Levy.RoundDiscExcisionStokes
public import Thurston.Levy.RoundExcisionCoordinates

@[expose] public section

/-! # Stokes for the quadratic quotient on a cap cut -/

open Set Filter Function Metric Topology Jacobians
open scoped Manifold ContDiff BigOperators TauCeti.ComplexManifold Classical

noncomputable section

namespace Thurston

private theorem norm_scaled_circle {r : ℝ} (hr : 0 < r) (t : Circle) :
    ‖((r : ℂ) * (t : ℂ))‖ = r := by
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]

set_option maxHeartbeats 750000 in
/-- The sum of quotient windings on the positively parametrized added
caps is the negative of the quotient order sum in the remaining core.
The required discs around the divisor points are constructed inside
the complement of the closed caps. -/
theorem exists_quotient_windings_of_cap_excision
    {J V Y : Type*} [Fintype J]
    [TopologicalSpace V] [T2Space V] [ChartedSpace ℂ V] [IsManifold 𝓘(ℂ) ω V]
    [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    {G : V → Y} {g : Y → V} (hg : LeftInverse g G) (hG : IsOpenEmbedding G)
    (hgHol : ∀ y ∈ range G, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g y)
    (Q : MeromorphicFunction V) (D E : V →₀ ℤ)
    (hQ : ∀ v, Q.orderW v = ((D v - E v : ℤ) : WithTop ℤ))
    (C : J → PartialDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ℂ Y ω) (r : J → ℝ) (hr : ∀ j, 0 < r j)
    (hC : ∀ j, closedBall 0 (r j) ⊆ (C j).source)
    (hDis : Pairwise fun i j => Disjoint (C i '' closedBall 0 (r i)) (C j '' closedBall 0 (r j)))
    (R : Set Y) (hR : R = (⋃ j, C j '' ball 0 (r j))ᶜ) (hRng : R ⊆ range G)
    (hNo : ∀ j z, z ∈ sphere 0 (r j) → D (g (C j z)) = 0 ∧ E (g (C j z)) = 0) :
    ∃ u : J → C(Circle, {z : ℂ // z ≠ 0}),
      (∑ j, nonzeroLoopDegree (u j)) =
        -((∑ v ∈ D.support.filter (fun v => G v ∈ R), D v) -
          ∑ v ∈ E.support.filter (fun v => G v ∈ R), E v) ∧
      ∀ j t, (u j t : ℂ) = Q.holoRepr (g (C j ((r j : ℂ) * (t : ℂ)))) := by
  classical
  let closedCaps := ⋃ j, C j '' closedBall 0 (r j)
  let W := range G \ closedCaps
  let S := (D.support ∪ E.support).filter (fun v => G v ∈ R)
  let I := ↥S
  let p (i : I) := G (i : V)
  have hLeft {y : Y} (hy : y ∈ range G) : G (g y) = y := by
    obtain ⟨v, rfl⟩ := hy
    rw [hg v]
  have hW : IsOpen W := by
    apply hG.isOpen_range.sdiff
    exact isClosed_iUnion_of_finite fun j =>
      ((isCompact_closedBall (0 : ℂ) (r j)).image_of_continuousOn
        ((C j).contMDiffOn_toFun.continuousOn.mono (hC j))).isClosed
  have hWR : W ⊆ R := by
    rw [hR]
    exact fun _ hz hy => hz.2 (iUnion_mono (fun _ => image_mono ball_subset_closedBall) hy)
  have hS (i : I) : ((i : V) ∈ D.support ∨ (i : V) ∈ E.support) ∧ p i ∈ R := by
    have h := Finset.mem_filter.1 i.2
    exact ⟨Finset.mem_union.1 h.1, h.2⟩
  have hp (i : I) : p i ∈ W := by
    refine ⟨mem_range_self _, ?_⟩
    intro hi
    obtain ⟨j, z, hz, he⟩ := mem_iUnion.1 hi
    have hz' : z ∈ sphere 0 (r j) := by
      rw [← closedBall_sdiff_ball]
      refine ⟨hz, ?_⟩
      intro hz'
      exact (hR ▸ (hS i).2) (mem_iUnion.2 ⟨j, z, hz', he⟩)
    have h := hNo j z hz'
    rw [he, hg (i : V)] at h
    rcases (hS i).1 with hD | hE
    · exact (Finsupp.mem_support_iff.1 hD) h.1
    · exact (Finsupp.mem_support_iff.1 hE) h.2
  obtain ⟨s, H, hH, hHDis, hOnly⟩ := exists_disjoint_round_excision_coordinates
    p (hG.injective.comp Subtype.val_injective) hW hp
  have hCapR (j : J) {z : ℂ} (hz : z ∈ sphere 0 (r j)) : C j z ∈ R := by
    rw [hR]
    intro h
    obtain ⟨k, w, hw, he⟩ := mem_iUnion.1 h
    by_cases hij : k = j
    · subst k
      have hEq := (C j).toPartialEquiv.injOn
        (hC j (ball_subset_closedBall hw)) (hC j (sphere_subset_closedBall hz)) he
      have hZ := mem_sphere_zero_iff_norm.1 hz
      exact (ne_of_lt (mem_ball_zero_iff.1 hw)) (hEq.symm ▸ hZ)
    · exact Set.disjoint_left.1 (hDis hij)
        ⟨w, ball_subset_closedBall hw, he⟩ (mem_image_of_mem _ (sphere_subset_closedBall hz))
  have hHoleW (i : I) (z : ℂ) (hz : z ∈ (H i).source) : H i z ∈ W :=
    (hH i).2.2.1 ((H i).map_source hz)
  let hNZ {y : Y} (hy : y ∈ R) (hD : D (g y) = 0) (hE : E (g y) = 0) :=
    normalized_core_quotient_contMDiffAt hG hgHol Q D E hQ (hRng hy) hD hE
  let f := Q.holoRepr ∘ g
  have hCapParam (j : J) (t : Circle) :
      ((r j : ℂ) * (t : ℂ)) ∈ sphere 0 (r j) :=
    mem_sphere_zero_iff_norm.2 (norm_scaled_circle (hr j) t)
  let u₀ (j : J) (t : Circle) := f (C j ((r j : ℂ) * (t : ℂ)))
  have hu₀ (j : J) (t : Circle) : u₀ j t ≠ 0 :=
    (hNZ (hCapR j (hCapParam j t)) (hNo j _ (hCapParam j t)).1 (hNo j _ (hCapParam j t)).2).2
  have huc (j : J) : Continuous (u₀ j) := by
    apply continuous_iff_continuousAt.2
    intro t
    have hZ := hCapParam j t
    have hD := ((C j).contMDiffOn_toFun.contMDiffAt ((C j).open_source.mem_nhds
      (hC j (sphere_subset_closedBall hZ)))).continuousAt
    have hA := (hNZ (hCapR j hZ) (hNo j _ hZ).1 (hNo j _ hZ).2).1.continuousAt
    have hParam : ContinuousAt (fun t : Circle => (r j : ℂ) * (t : ℂ)) t :=
      (continuous_const.mul (continuous_subtype_val : Continuous (fun t : Circle => (t : ℂ)))).continuousAt
    have hCParam : ContinuousAt (fun t : Circle => C j ((r j : ℂ) * (t : ℂ))) t :=
      ContinuousAt.comp (x := t) hD hParam
    exact ContinuousAt.comp (g := f) (x := t) hA hCParam
  let u (j : J) : C(Circle, {z : ℂ // z ≠ 0}) :=
    ⟨fun t => ⟨u₀ j t, hu₀ j t⟩, (huc j).subtype_mk _⟩
  have hHole (i : I) :
      ∃ u : C(Circle, {z : ℂ // z ≠ 0}),
        nonzeroLoopDegree u = D i - E i ∧
        ∀ t : Circle, (u t : ℂ) = f (H i ((s i : ℂ) * (t : ℂ))) := by
    let e : ℂ → V := g ∘ H i
    let U := (H i).source
    have hHol (z : ℂ) (hz : z ∈ U) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e z :=
      (hgHol _ (hHoleW i z hz).1).comp z
        (((H i).contMDiffOn_toFun.contMDiffAt ((H i).open_source.mem_nhds hz)).mdifferentiableAt (by simp))
    have he : InjOn e U := by
      intro x hx y hy heq
      apply (H i).toPartialEquiv.injOn hx hy
      exact (hLeft (hHoleW i x hx).1).symm.trans ((congrArg G heq).trans (hLeft (hHoleW i y hy).1))
    let P : Finset ℂ := {0}
    have h₀ : e 0 = (i : V) := by
      change g (H i 0) = (i : V)
      rw [(hH i).2.1]
      exact hg (i : V)
    have hOrders (z : ℂ) (hz : z ∈ U) := meromorphicFunction_comp_coordinate_order
      Q (H i).open_source hHol he hz
    have hNoOther (z : ℂ) (hz : z ∈ U) (hz₀ : z ≠ 0) : D (e z) = 0 ∧ E (e z) = 0 := by
      by_contra h
      have hSupport : e z ∈ D.support ∪ E.support := by
        simpa only [Finset.mem_union, Finsupp.mem_support_iff] using not_and_or.mp h
      have hIn : G (e z) ∈ R := (hLeft (hHoleW i z hz).1).symm ▸ hWR (hHoleW i z hz)
      have hS' : e z ∈ S := Finset.mem_filter.2 ⟨hSupport, hIn⟩
      let j : I := ⟨e z, hS'⟩
      have hj : p j ∈ (H i).target := by
        change G (e z) ∈ (H i).target
        rw [show G (e z) = H i z from hLeft (hHoleW i z hz).1]
        exact (H i).map_source hz
      have hZ : e z = (i : V) := congrArg Subtype.val (hOnly i j hj)
      exact hz₀ (he hz ((hH i).2.2.2 (mem_closedBall_self (hH i).1.le)) (hZ.trans h₀.symm))
    obtain ⟨u, -, hu, -, hVal, -⟩ := exists_normalized_round_boundary_windings
      (H i).open_source (fun z hz => (hOrders z hz).1) (hH i).1 (hH i).2.2.2 P
      (fun _ => D i - E i)
      (fun z hzP => (Finset.mem_singleton.1 hzP).symm ▸ mem_ball_self (hH i).1)
      (fun z hz hzP => by
        have hD := hNoOther z hz (by simpa [P] using hzP)
        rw [(hOrders z hz).2, hQ, hD.1, hD.2]
        simp)
      (fun z hzP => by
        have hZ := Finset.mem_singleton.1 hzP
        subst z
        rw [(hOrders 0 ((hH i).2.2.2 (mem_closedBall_self (hH i).1.le))).2, hQ, h₀])
    refine ⟨u, by simpa [P] using hu, ?_⟩
    intro t
    let z := (s i : ℂ) * (t : ℂ)
    have hS : z ∈ sphere 0 (s i) := mem_sphere_zero_iff_norm.2 (norm_scaled_circle (hH i).1 t)
    have hU := (hH i).2.2.2 (sphere_subset_closedBall hS)
    have hz₀ : z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 (hH i).1.ne') (Circle.coe_ne_zero t)
    have hD := hNoOther z hU hz₀
    have hOrd : 0 ≤ Q.orderW (e z) := by simp [hQ, hD.1, hD.2]
    exact (hVal t).trans
      (meromorphicFunction_holoRepr_comp_coordinate Q (H i).open_source hHol he hU hOrd).symm
  choose v hv hVal using hHole
  let D' : J ⊕ I → PartialDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ℂ Y ω := Sum.elim C H
  let r' : J ⊕ I → ℝ := Sum.elim r s
  have hr' : ∀ i, 0 < r' i := by
    intro i
    cases i with
    | inl j => exact hr j
    | inr i => exact (hH i).1
  have hSource : ∀ i, closedBall 0 (r' i) ⊆ (D' i).source := by
    intro i
    cases i with
    | inl i => exact hC i
    | inr i => exact (hH i).2.2.2
  have hCross (j : J) (i : I) : Disjoint (C j '' closedBall 0 (r j)) (H i '' closedBall 0 (s i)) := by
    refine Set.disjoint_left.2 ?_
    rintro y hy ⟨z, hz, rfl⟩
    exact (hHoleW i z ((hH i).2.2.2 hz)).2 (mem_iUnion.2 ⟨j, hy⟩)
  have hPair : Pairwise fun i j => Disjoint (D' i '' closedBall 0 (r' i)) (D' j '' closedBall 0 (r' j)) := by
    intro i j hij
    cases i <;> cases j
    · exact hDis (fun h => hij (congrArg Sum.inl h))
    · exact hCross _ _
    · exact (hCross _ _).symm
    · exact hHDis (fun h => hij (congrArg Sum.inr h))
  have hOff (y : Y) (hy : y ∉ ⋃ i, D' i '' ball 0 (r' i)) :
      ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f y ∧ f y ≠ 0 := by
    have hR' : y ∈ R := by
      rw [hR]
      rintro h
      obtain ⟨j, h⟩ := mem_iUnion.1 h
      exact hy (mem_iUnion.2 ⟨Sum.inl j, h⟩)
    have hOffDE : D (g y) = 0 ∧ E (g y) = 0 := by
      by_contra h
      have hDS : g y ∈ D.support ∪ E.support := by
        simpa only [Finset.mem_union, Finsupp.mem_support_iff] using not_and_or.mp h
      have hG' := hLeft (hRng hR')
      let i : I := ⟨g y, Finset.mem_filter.2 ⟨hDS, hG'.symm ▸ hR'⟩⟩
      exact hy (mem_iUnion.2 ⟨Sum.inr i, 0, mem_ball_self (hH i).1, (hH i).2.1.trans hG'⟩)
    exact hNZ hR' hOffDE.1 hOffDE.2
  let U' : J ⊕ I → C(Circle, {z : ℂ // z ≠ 0}) := Sum.elim u v
  have hU' : ∀ i t, (U' i t : ℂ) = f (D' i ((r' i : ℂ) * (t : ℂ))) := by
    intro i
    cases i with
    | inl i => exact fun t => rfl
    | inr i => exact hVal i
  have hSum := sum_windings_eq_zero_on_complement_of_round_discs D' r' hr' hSource hPair f
    (fun y hy => (hOff y hy).1) (fun y hy => (hOff y hy).2) U' hU'
  rw [Fintype.sum_sum_type] at hSum
  have hvSum : (∑ i : I, nonzeroLoopDegree (v i)) =
      ∑ v ∈ S, (D v - E v) := by
    simp only [hv]
    exact Finset.sum_coe_sort S (fun v => D v - E v)
  change (∑ j, nonzeroLoopDegree (u j)) + (∑ i, nonzeroLoopDegree (v i)) = 0 at hSum
  rw [hvSum] at hSum
  dsimp only [S] at hSum
  have hOrders := sum_finsupp_sub_on_union_support D E (G ⁻¹' R)
  simp only [mem_preimage] at hOrders
  rw [hOrders] at hSum
  exact ⟨u, by omega, fun _ _ => rfl⟩

end Thurston
