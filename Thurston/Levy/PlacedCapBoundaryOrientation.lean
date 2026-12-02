module

public import Thurston.Levy.PlacedPuncturedCore
public import Thurston.Levy.BorderedQuadraticIndex
public import Thurston.Levy.PuncturedEndAtlas

@[expose] public section

/-! # Boundary orientations of the actual placed cap circles -/

open Set Function Metric Topology TauCeti LiZhongQC
open scoped ContDiff Manifold
noncomputable section
namespace Thurston

/-- An injective placement of a larger cut preserves the interior of
the smaller cut, since its restriction to the open neighbourhood is
an open embedding of surfaces. -/
theorem mem_interior_placed_core_iff
    {B X : Type*}
    [TopologicalSpace B] [ChartedSpace ℂ B] [TopologicalSpace X] [ChartedSpace ℂ X]
    {K L : Set B} (hKL : K ⊆ interior L) (J : C(L, X)) (hJ : Injective J)
    (x : interior L) :
    J ⟨x, interior_subset x.2⟩ ∈ interior (J '' ((Subtype.val : L → B) ⁻¹' K)) ↔
      (x : B) ∈ interior K := by
  let F (v : interior L) := J ⟨v, interior_subset v.2⟩
  let U : Set X := J '' ((Subtype.val : L → B) ⁻¹' K)
  have hF : IsOpenEmbedding F :=
    isOpenEmbedding_compactPlacement_restrict isOpen_interior interior_subset J hJ
  have hPre : F ⁻¹' U = (Subtype.val : interior L → B) ⁻¹' K := by
    ext y
    constructor
    · rintro ⟨z, hz, he⟩
      have hz' : ((y : B) : B) = (z : B) := congrArg (Subtype.val : L → B) (hJ he).symm
      change (y : B) ∈ K
      rw [hz']
      exact hz
    · intro hy
      exact ⟨⟨y, interior_subset y.2⟩, hy, rfl⟩
  have hv := (isOpen_interior : IsOpen (interior L)).isOpenMap_subtype_val
  have h := hF.isOpenMap.preimage_interior_eq_interior_preimage hF.continuous (s := U)
  rw [hPre, ← hv.preimage_interior_eq_interior_preimage continuous_subtype_val] at h
  exact Set.ext_iff.1 h x

/-- A round cap chart whose placement agrees with the larger core
has the boundary orientation needed for the index theorem. -/
theorem exists_holomorphicCapBoundary_of_placed_round_chart
    {B X : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ω B]
    [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    (D : PuncturedEndAtlas B) (t r : D.Index → ℝ)
    (ht : ∀ i, 0 < t i) (htr : ∀ i, t i < r i) (hr : ∀ i, r i < 1)
    (i : D.Index) {A : Finset X} :
    let K := (⋃ j, D.cap j '' {z | ‖(z : ℂ)‖ < r j})ᶜ
    let L := (⋃ j, D.cap j '' {z | ‖(z : ℂ)‖ < t j})ᶜ
    let f := (puncturedEndChart D.cap D.embedding i).symm
    ∀ (J : C(L, X)) (hJ : Injective J),
      let C := J '' ((Subtype.val : L → B) ⁻¹' K)
      ∀ {U : Set ℂ} (hU : IsOpen U) (hUdisc : U ⊆ unitDiscPuncturedOpen)
        (hF : MapsTo f U (interior L))
        (hCircle : ∀ z : Circle, (r i : ℂ) * (z : ℂ) ∈ U)
        (g : ℂ → puncturedOpens A) (hg : ∀ z ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g z)
        (hEq : ∀ z (hz : z ∈ U), (g z : X) = J ⟨f z, interior_subset (hF hz)⟩)
        (γ : C(Circle, puncturedOpens A)) (hγ : ∀ z, γ z = g ((r i : ℂ) * (z : ℂ))),
        ∃ P : HolomorphicCapBoundary (K := C) γ, P.radius = r i ∧ P.chart = g := by
  intro K L f J hJ C U hU hUdisc hF hCircle g hg hEq γ hγ
  let : Finite D.Index := D.index_finite
  let : T2Space (PunctureFilling D.cap) := D.hausdorff_filling
  have hKL : K ⊆ interior L :=
    punctured_core_subset_interior_of_smaller_radii D.cap D.embedding D.disjoint ht hr htr
  have hRef (z : ℂ) (hz : z ∈ U) : f z = D.cap i (⟨z, hUdisc hz⟩ : unitDiscPuncturedOpen) :=
    puncturedEndChart_symm _ _ _ ⟨z, hUdisc hz⟩
  refine ⟨⟨r i, (ht i).trans (htr i), U, hU, hCircle, g, hg, ?_, hγ, ?_, ?_⟩, rfl, rfl⟩
  · intro z hz w hw he
    have h := hJ ((hEq z hz).symm.trans ((congrArg Subtype.val he).trans (hEq w hw)))
    have hf : f z = f w := congrArg (Subtype.val : L → B) h
    rw [hRef z hz, hRef w hw] at hf
    exact congrArg Subtype.val ((D.embedding i).injective hf)
  · intro z hz hlt
    rw [hEq z hz]
    rintro ⟨x, hx, h⟩
    have hv := congrArg (Subtype.val : L → B) (hJ h)
    exact hx (mem_iUnion.2 ⟨i, ⟨z, hUdisc hz⟩, hlt, (hRef z hz).symm.trans hv.symm⟩)
  · intro z hz hgt
    rw [hEq z hz]
    apply (mem_interior_placed_core_iff hKL J hJ ⟨f z, hF hz⟩).2
    change f z ∈ interior K
    rw [(interior_frontier_core_of_punctured_caps D.cap D.embedding D.disjoint r
      (fun j => (ht j).trans (htr j)) hr).1, hRef z hz]
    intro he
    obtain ⟨j, w, hw, hEq⟩ := mem_iUnion.1 he
    by_cases hij : i = j
    · subst j
      have he := (D.embedding i).injective hEq
      change ‖(w : ℂ)‖ ≤ r i at hw
      rw [he] at hw
      exact not_le_of_gt hgt hw
    · exact Set.disjoint_left.1 (D.disjoint hij) (mem_range_self ⟨z, hUdisc hz⟩) ⟨w, hEq⟩

end Thurston

