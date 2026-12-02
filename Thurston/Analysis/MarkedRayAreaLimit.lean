module

public import Thurston.Analysis.RayProjectedLimitMeasure

@[expose] public section

/-! # The intrinsic rescaled measure and its limit on a marked ray -/

open Set Function Filter Topology MeasureTheory LiZhongQC
open scoped Manifold ContDiff ENNReal

noncomputable section
namespace Thurston

/-- The absolute area of the rescaled quadratic differential, expressed
in the fixed source marking. -/
def rayReferenceArea
    {Y Z : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [TopologicalSpace Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]
    [SecondCountableTopology Z] [Nonempty Z] [MeasurableSpace Z] [BorelSpace Z]
    (ψ : Y ≃ₜ Z) (r : Z → ℂ → ℂ) (t : ℝ) : Measure Y :=
  ENNReal.ofReal (Real.exp (2 * t)) • Measure.map ψ.symm (quadAreaMeasure r)

/-- The reference measure on a measurable region is the rescaled area
of its image in the marked surface at that time. -/
theorem rayReferenceArea_apply
    {Y Z : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [TopologicalSpace Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]
    [SecondCountableTopology Z] [Nonempty Z] [MeasurableSpace Z] [BorelSpace Z]
    (ψ : Y ≃ₜ Z) (r : Z → ℂ → ℂ) (t : ℝ) {B : Set Y} (hB : MeasurableSet B) :
    rayReferenceArea ψ r t B = ENNReal.ofReal (Real.exp (2 * t)) * quadAreaMeasure r (ψ '' B) := by
  have hImage : ψ.symm ⁻¹' B = ψ '' B := by
    ext z
    constructor
    · exact fun h => ⟨ψ.symm z, h, ψ.apply_symm_apply z⟩
    · rintro ⟨y, hy, rfl⟩
      change ψ.symm (ψ y) ∈ B
      rwa [ψ.symm_apply_apply]
  rw [rayReferenceArea, smul_apply, smul_eq_mul,
    Measure.map_apply ψ.symm.continuous.measurable hB, hImage]

/-- With the two-time area comparison and vanishing exterior mass,
the rescaled quadratic area has a limiting projected measure of mass
equal to the positive limit of the rescaled energies. -/
theorem exists_limit_measure_of_marked_ray_area
    {Y X : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [MeasurableSpace X]
    {Z : ℝ → Type*} [∀ t, TopologicalSpace (Z t)] [∀ t, ChartedSpace ℂ (Z t)]
    [∀ t, IsManifold 𝓘(ℂ) ω (Z t)] [∀ t, SecondCountableTopology (Z t)] [∀ t, Nonempty (Z t)]
    [∀ t, MeasurableSpace (Z t)] [∀ t, BorelSpace (Z t)]
    (ψ : ∀ t, Y ≃ₜ Z t) (r : ∀ t, Z t → ℂ → ℂ)
    (hr : ∀ t, IsHolQuadDiff (r t)) (hfin : ∀ t, quadDiffNorm (r t) ≠ ⊤)
    {V : Set Y} (hV : MeasurableSet V) {G : Y → X} (hG : Measurable G) {ρ : Measure X}
    {E : ℝ} (hE : 0 < E) :
    let ν (t : ℝ) := rayReferenceArea (ψ t) (r t) t
    let e (t : ℝ) := Real.exp (2 * t) * (quadDiffNorm (r t)).toReal
    let lam (t : ℝ) := rayProjectedArea G V (ν t)
    Tendsto e atTop (𝓝 E) → (∀ t ≥ 0, e t ≤ E) →
    (∀ s t : ℝ, 0 ≤ s → s ≤ t → ∀ B : Set Y, MeasurableSet B →
      let δ := ENNReal.ofReal (e t - e s + 2 * Real.sqrt (2 * E * (e t - e s)))
      ν t B ≤ ν s B + δ ∧ ν s B ≤ ν t B + δ) →
    Tendsto (fun t => ν t Vᶜ) atTop (𝓝 0) →
    (∀ t, lam t ≪ ρ) →
    ∃ νLim : Measure Y, IsFiniteMeasure νLim ∧ νLim Vᶜ = 0 ∧
      (∀ B : Set Y, MeasurableSet B → Tendsto (fun t => ν t B) atTop (𝓝 (νLim B))) ∧
      let lamLim := rayProjectedArea G V νLim
      0 < lamLim univ ∧ lamLim univ = ENNReal.ofReal E ∧ lamLim ≪ ρ ∧
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ B : Set X, MeasurableSet B →
        lamLim B ≤ lam t B + ε ∧ lam t B ≤ lamLim B + ε := by
  intro ν e lam he heE hvar hext hAC
  have hMass (t : ℝ) : ν t univ = ENNReal.ofReal (e t) := by
    rw [rayReferenceArea_apply (ψ t) (r t) t MeasurableSet.univ, Set.image_univ, Set.range_eq_univ.2 (ψ t).surjective,
      quadAreaMeasure_univ (hr t)]
    rw [ENNReal.ofReal_mul (Real.exp_nonneg _), ENNReal.ofReal_toReal (hfin t)]
  have (t : ℝ) : IsFiniteMeasure (ν t) :=
    ⟨(hMass t).symm ▸ ENNReal.ofReal_lt_top⟩
  have hMt : Tendsto (fun t => ν t univ) atTop (𝓝 (ENNReal.ofReal E)) := by
    have h := (ENNReal.continuous_ofReal.tendsto E).comp he
    exact (funext hMass).symm ▸ h
  have hC := eventually_uniform_region_variation_of_energy_bound ν hE.le he heE hvar
  obtain ⟨νLim, hfinLim, hz, hν, hM, hac, -, hlam⟩ :=
    exists_ray_projected_area_limit ν hV hG hMt hext hC hAC
  exact ⟨νLim, hfinLim, hz, hν, hM.symm ▸ ENNReal.ofReal_pos.2 hE, hM, hac, hlam⟩

end Thurston
