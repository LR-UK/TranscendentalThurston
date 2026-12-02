module

public import Thurston.Analysis.ProjectedAreaContinuous
public import Thurston.Analysis.FibreMultiplicity

@[expose] public section

/-! # Recovering compact source mass and bounding its multiplicity -/

open Set Filter Function Topology MeasureTheory
open scoped ENNReal
noncomputable section

namespace Thurston

/-- If the compact source contains almost all the mass, a target
region carrying twice the error still has a positive contribution
from that compact source. -/
theorem compact_preimage_mass_ge_of_projected_mass
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Nonempty Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    (μ : Measure X) {V K : Set X} (hV : MeasurableSet V)
    {G : X → Y} (hG : ContinuousOn G V) {B : Set Y} (hB : MeasurableSet B)
    {b : ℝ≥0∞} (hb : b ≠ ⊤)
    (hMass : b + b ≤ rayProjectedArea G V μ B) (hCompact : μ Kᶜ ≤ b) :
    b ≤ μ (K ∩ G ⁻¹' B) := by
  classical
  let J := V.piecewise G (fun _ => Classical.arbitrary Y)
  have hJ : Measurable J := hG.measurable_piecewise continuousOn_const hV
  have hGm : AEMeasurable G (μ.restrict V) :=
    hJ.aemeasurable.congr ((ae_restrict_mem hV).mono fun _ hx => piecewise_eq_of_mem _ _ _ hx)
  rw [rayProjectedArea, Measure.map_apply_of_aemeasurable hGm hB,
    Measure.restrict_apply' hV] at hMass
  have hSub : G ⁻¹' B ∩ V ⊆ (K ∩ G ⁻¹' B) ∪ Kᶜ := by
    intro x hx
    by_cases hxK : x ∈ K
    · exact Or.inl ⟨hxK, hx.1⟩
    · exact Or.inr hxK
  apply ENNReal.le_of_add_le_add_right hb
  exact hMass.trans ((measure_mono hSub).trans ((measure_union_le _ _).trans (add_le_add le_rfl hCompact)))

/-- A bound for the fibres in one fixed compact part is unchanged
under each commuting pair of source and target markings. -/
theorem fibre_bound_of_commuting_markings
    {X Y X' Y' : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']
    (ψ : X ≃ₜ X') (φ : Y ≃ₜ Y') {G : X → Y} {G' : X' → Y'} {K : Set X}
    (hcomm : ∀ x ∈ K, G' (ψ x) = φ (G x)) {N : ℕ}
    (hN : ∀ y, (K ∩ G ⁻¹' {y}).Finite ∧ (K ∩ G ⁻¹' {y}).ncard ≤ N) (y : Y') :
    ((ψ '' K) ∩ G' ⁻¹' {y}).Finite ∧ ((ψ '' K) ∩ G' ⁻¹' {y}).ncard ≤ N := by
  have he : ψ '' (K ∩ G ⁻¹' {φ.symm y}) = (ψ '' K) ∩ G' ⁻¹' {y} := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨mem_image_of_mem _ hz.1, ?_⟩
      change G' (ψ z) = y
      rw [hcomm z hz.1, show G z = φ.symm y from hz.2, φ.apply_symm_apply]
    · rintro ⟨⟨z, hz, rfl⟩, hy⟩
      refine ⟨z, ⟨hz, ?_⟩, rfl⟩
      change G z = φ.symm y
      apply φ.injective
      rw [φ.apply_symm_apply, ← hcomm z hz]
      exact hy
  rw [← he, ncard_image_of_injective _ ψ.injective]
  exact ⟨(hN (φ.symm y)).1.image _, (hN (φ.symm y)).2⟩

/-- A compact part with a locally injective map has a uniform
multiplicity bound for any commuting source and target markings. -/
theorem finite_fibre_bound_of_commuting_markings
    {X Y X' Y' : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']
    (ψ : X ≃ₜ X') (φ : Y ≃ₜ Y') {G : X → Y} {G' : X' → Y'} {K : Set X}
    (hK : IsCompact K) (hG : ∀ x ∈ K, ∃ W ∈ 𝓝 x, InjOn G W)
    (hcomm : ∀ x ∈ K, G' (ψ x) = φ (G x)) :
    ∃ N : ℕ, 0 < N ∧ ∀ y : Y', ((ψ '' K) ∩ G' ⁻¹' {y}).Finite ∧
      ((ψ '' K) ∩ G' ⁻¹' {y}).ncard ≤ N := by
  obtain ⟨N, hN⟩ := exists_ncard_fibre_le hK hG
  exact ⟨N + 1, Nat.succ_pos N, fibre_bound_of_commuting_markings ψ φ hcomm
    (fun y => ⟨(hN y).1, (hN y).2.trans (Nat.le_succ N)⟩)⟩


end Thurston
