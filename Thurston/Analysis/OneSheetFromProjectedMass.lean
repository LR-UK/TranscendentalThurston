module

public import Thurston.Analysis.ActualOneSheet
public import Thurston.Analysis.ProjectedCompactMass

@[expose] public section

/-! # One actual inverse branch from projected mass and a compact source core -/

open Set Filter Function Topology Metric MeasureTheory LiZhongQC
open scoped Manifold ContDiff ENNReal
noncomputable section

namespace Thurston

/-- Target mass above a buffered disc and tightness on a compact
source give a definite actual holomorphic inverse sheet. The bound
depends only on the fixed fibre multiplicity and the disc radii. -/
theorem exists_definite_sheet_from_projected_chart_mass
    {X Y X' Y' : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Nonempty Y]
    [TopologicalSpace X'] [T2Space X'] [SecondCountableTopology X'] [Nonempty X']
    [TopologicalSpace Y'] [ChartedSpace ℂ X'] [ChartedSpace ℂ Y']
    [IsManifold 𝓘(ℂ) ω X'] [IsManifold 𝓘(ℂ) ω Y']
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace X'] [MeasurableSpace Y']
    [BorelSpace X] [BorelSpace Y] [BorelSpace X'] [BorelSpace Y']
    (ψ : X ≃ₜ X') (φ : Y ≃ₜ Y') {G : X → Y} {G' : X' → Y'}
    {V K : Set X} (hV : MeasurableSet V) (hG : ContinuousOn G V)
    (hK : IsCompact K) (hKV : K ⊆ V)
    (hcomm : ∀ x ∈ V, G' (ψ x) = φ (G x))
    {V' : Set X'} (hV' : IsOpen V') (hK' : ψ '' K ⊆ V')
    (hcov : IsCoveringMap (fun x : V' => G' x))
    (hG' : ∀ x ∈ V', MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G' x)
    {N : ℕ} (hN : 0 < N)
    (hcount : ∀ y, ((ψ '' K) ∩ G' ⁻¹' {y}).Finite ∧ ((ψ '' K) ∩ G' ⁻¹' {y}).ncard ≤ N)
    {r : X' → ℂ → ℂ} (hr : IsHolQuadDiff r) (hrf : quadDiffNorm r ≠ ⊤)
    {z₀ : ℂ} {R₀ R₁ R₂ : ℝ} (h₀ : 0 < R₀) (h₁ : R₀ < R₁) (h₂ : R₁ < R₂)
    {e : ℂ → Y'} (he : ∀ z ∈ ball z₀ R₂, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e z)
    (hei : InjOn e (ball z₀ R₂)) (hW₀ : MeasurableSet (e '' ball z₀ R₀))
    {a : ℝ} (ha : 0 < a) :
    let μ := Measure.map ψ.symm (quadAreaMeasure r)
    let W := e '' ball z₀ R₀
    ENNReal.ofReal (2 * a) ≤ rayProjectedArea G V μ (φ.symm '' W) →
    μ Kᶜ ≤ ENNReal.ofReal a →
    let C := (Real.pi * ((R₁ - R₀) / 2) ^ 2)⁻¹
    ∃ b : ℂ → X', MapsTo b (ball z₀ R₂) V' ∧ InjOn b (ball z₀ R₂) ∧
      (∀ z ∈ ball z₀ R₂, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) b z) ∧
      EqOn (G' ∘ b) e (ball z₀ R₂) ∧
      a / (2 * N * C * volume.real (ball z₀ R₀)) ≤ (quadAreaMeasure r).real (b '' ball z₀ R₁) := by
  intro μ W hMass hTail C
  have hW : MeasurableSet (φ.symm '' W) :=
    φ.symm.measurableEmbedding.measurableSet_image.2 hW₀
  have hm : ENNReal.ofReal a + ENNReal.ofReal a ≤ rayProjectedArea G V μ (φ.symm '' W) := by
    rw [← ENNReal.ofReal_add ha.le ha.le, show a + a = 2 * a by ring]
    exact hMass
  have hCore := compact_preimage_mass_ge_of_projected_mass μ hV hG hW ENNReal.ofReal_ne_top hm hTail
  have hSet : ψ '' (K ∩ G ⁻¹' (φ.symm '' W)) = ψ '' K ∩ G' ⁻¹' W := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨mem_image_of_mem _ hz.1, ?_⟩
      obtain ⟨w, hw, hzw⟩ := hz.2
      change G' (ψ z) ∈ W
      rw [hcomm z (hKV hz.1), ← hzw, φ.apply_symm_apply]
      exact hw
    · rintro ⟨⟨z, hz, rfl⟩, hWz⟩
      have hφ : φ (G z) ∈ W := hcomm z (hKV hz) ▸ hWz
      exact ⟨z, ⟨hz, φ (G z), hφ, φ.symm_apply_apply (G z)⟩, rfl⟩
  have hTransport : μ (K ∩ G ⁻¹' (φ.symm '' W)) = quadAreaMeasure r ((ψ '' K) ∩ G' ⁻¹' W) := by
    rw [← hSet, ψ.image_eq_preimage_symm, ψ.symm.measurableEmbedding.map_apply]
  rw [hTransport] at hCore
  have hfin : quadAreaMeasure r ((ψ '' K) ∩ G' ⁻¹' W) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rwa [quadAreaMeasure_univ hr])
      (measure_mono (subset_univ _))
  have hLower := ENNReal.toReal_mono hfin hCore
  rw [ENNReal.toReal_ofReal ha.le] at hLower
  exact exists_branch_with_definite_quadArea_on_buffered_chart hr hrf hV' hcov hG'
    (hK.image ψ.continuous).isClosed.measurableSet hK' hN hcount h₀ h₁ h₂ he hei ha hLower


/-- The same selection in a preferred target coordinate. -/
theorem exists_definite_sheet_from_projected_disc_mass
    {X Y X' Y' : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Nonempty Y]
    [TopologicalSpace X'] [T2Space X'] [SecondCountableTopology X'] [Nonempty X']
    [TopologicalSpace Y'] [ChartedSpace ℂ X'] [ChartedSpace ℂ Y']
    [IsManifold 𝓘(ℂ) ω X'] [IsManifold 𝓘(ℂ) ω Y']
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace X'] [MeasurableSpace Y']
    [BorelSpace X] [BorelSpace Y] [BorelSpace X'] [BorelSpace Y']
    (ψ : X ≃ₜ X') (φ : Y ≃ₜ Y') {G : X → Y} {G' : X' → Y'}
    {V K : Set X} (hV : MeasurableSet V) (hG : ContinuousOn G V)
    (hK : IsCompact K) (hKV : K ⊆ V) (hcomm : ∀ x ∈ V, G' (ψ x) = φ (G x))
    {V' : Set X'} (hV' : IsOpen V') (hK' : ψ '' K ⊆ V')
    (hcov : IsCoveringMap (fun x : V' => G' x))
    (hG' : ∀ x ∈ V', MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G' x)
    {N : ℕ} (hN : 0 < N)
    (hcount : ∀ y, ((ψ '' K) ∩ G' ⁻¹' {y}).Finite ∧ ((ψ '' K) ∩ G' ⁻¹' {y}).ncard ≤ N)
    {r : X' → ℂ → ℂ} (hr : IsHolQuadDiff r) (hrf : quadDiffNorm r ≠ ⊤)
    (x : Y') {z₀ : ℂ} {R₀ R₁ R₂ : ℝ} (h₀ : 0 < R₀) (h₁ : R₀ < R₁) (h₂ : R₁ < R₂)
    (hchart : ball z₀ R₂ ⊆ (chartAt ℂ x).target) {a : ℝ} (ha : 0 < a) :
    let μ := Measure.map ψ.symm (quadAreaMeasure r)
    let W := (chartAt ℂ x).symm '' ball z₀ R₀
    ENNReal.ofReal (2 * a) ≤ rayProjectedArea G V μ (φ.symm '' W) →
    μ Kᶜ ≤ ENNReal.ofReal a →
    let C := (Real.pi * ((R₁ - R₀) / 2) ^ 2)⁻¹
    ∃ b : ℂ → X', MapsTo b (ball z₀ R₂) V' ∧ InjOn b (ball z₀ R₂) ∧
      (∀ z ∈ ball z₀ R₂, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) b z) ∧
      EqOn (G' ∘ b) (chartAt ℂ x).symm (ball z₀ R₂) ∧
      a / (2 * N * C * volume.real (ball z₀ R₀)) ≤ (quadAreaMeasure r).real (b '' ball z₀ R₁) := by
  have hOpenW : IsOpen ((chartAt ℂ x).symm '' ball z₀ R₀) :=
    (chartAt ℂ x).symm.isOpen_image_of_subset_source isOpen_ball
      ((ball_subset_ball (h₁.le.trans h₂.le)).trans hchart)
  exact exists_definite_sheet_from_projected_chart_mass ψ φ hV hG hK hKV hcomm hV' hK' hcov hG'
    hN hcount hr hrf h₀ h₁ h₂
    (fun _ hz => mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ x) (hchart hz))
    ((chartAt ℂ x).symm.injOn.mono hchart) hOpenW.measurableSet ha

end Thurston
