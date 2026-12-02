module

public import Thurston.Levy.StableRayCollarGeometry

@[expose] public section

/-! # Positive stable compact-part mass on the marked ray -/

open Set Filter Function Topology MeasureTheory LiZhongQC
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Thurston

/-- A nonzero uniform limit of the projected area yields positive
mass on a stable compact part. The stable input is only geometric. -/
theorem exists_positive_stable_core_of_ray_area
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {Y : ℝ → Type*} [∀ t, TopologicalSpace (Y t)] [∀ t, T2Space (Y t)]
    [∀ t, ChartedSpace ℂ (Y t)] [∀ t, IsManifold 𝓘(ℂ) ω (Y t)]
    [∀ t, SecondCountableTopology (Y t)] [∀ t, Nonempty (Y t)]
    [∀ t, MeasurableSpace (Y t)] [∀ t, BorelSpace (Y t)]
    (φ : ∀ t, X ≃ₜ Y t) (q : ∀ t, Y t → ℂ → ℂ)
    (hq : ∀ t, IsHolQuadDiff (q t)) (hunit : ∀ t, quadDiffNorm (q t) ≤ 1)
    (μ : Measure X) [SigmaFinite μ] (hArea : ∀ t, Measure.map (φ t).symm (quadAreaMeasure (q t)) = μ)
    (lam : ℝ → Measure X) [∀ t, IsFiniteMeasure (lam t)] (lamLim : Measure X)
    [IsFiniteMeasure lamLim] (hac : ∀ t, lam t ≪ μ)
    {E : ℝ} (hE : 0 < E) (hLim : lamLim univ = ENNReal.ofReal E)
    (hUnif : ∀ ε : ℝ≥0∞, 0 < ε → ∃ s₀ : ℝ, ∀ s ≥ s₀, ∀ B : Set X, MeasurableSet B →
      lamLim B ≤ lam s B + ε ∧ lam s B ≤ lamLim B + ε)
    {K₀ : ℝ} (hK : 0 < K₀) {d : ℕ} (hd : 0 < d)
    (cyl : ℝ → Finset (Set X)) (hCard : ∀ t, (cyl t).card ≤ d)
    (hMeas : ∀ t, ∀ C ∈ cyl t, MeasurableSet C)
    (hUnion : ∀ᶠ t in atTop, (⋃ C ∈ cyl t, C) =
      (φ t).symm '' longMaximalFlatCylinderRegion (q t) (ENNReal.ofReal K₀))
    (hExit : ∀ t, ∀ C ∈ cyl t, ∃ A a b : ℝ, 0 < A ∧ a ≠ 0 ∧ K₀ < tiltedMod A a b t ∧
      ∀ u, t < u → tiltedMod A a b u = K₀ → Disjoint C (⋃ C' ∈ cyl u, C'))
    (StableCompact : (ℕ → ℝ) → (ℕ → Set X) → Prop)
    (hStable : ∀ t K σ, StrictMono σ → StableCompact t K → StableCompact (t ∘ σ) (K ∘ σ))
    (hGeom : ∀ t : ℕ → ℝ, Tendsto t atTop atTop →
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ Nonempty (StableRayCollarGeometry φ StableCompact (t ∘ σ))) :
    ∃ (t : ℕ → ℝ) (K : ℕ → Set X) (a : ℝ≥0∞),
      Tendsto t atTop atTop ∧ StableCompact t K ∧ 0 < a ∧ ∀ n, a ≤ lam (t n) (K n) := by
  have hTV : ∀ ε : ℝ≥0∞, 0 < ε → ∃ s₀ : ℝ, ∀ s ≥ s₀, ∀ t ≥ s₀, ∀ B : Set X, MeasurableSet B →
      lam s B ≤ lam t B + ε := by
    intro ε hε
    obtain ⟨s₀, hs₀⟩ := hUnif (ε / 2) (ENNReal.half_pos hε.ne')
    refine ⟨s₀, fun s hs t ht B hB => ?_⟩
    calc lam s B ≤ lamLim B + ε / 2 := (hs₀ s hs B hB).2
      _ ≤ (lam t B + ε / 2) + ε / 2 := add_le_add (hs₀ t ht B hB).1 le_rfl
      _ = lam t B + ε := by rw [add_assoc, ENNReal.add_halves]
  have hmass : Tendsto (fun t => (lam t).real univ) atTop (𝓝 E) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    obtain ⟨s₀, hs₀⟩ := hUnif (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.2 (half_pos hε))
    filter_upwards [eventually_ge_atTop s₀] with t ht
    obtain ⟨h₁, h₂⟩ := hs₀ t ht univ MeasurableSet.univ
    have htFin := measure_ne_top (lam t) univ
    have hLimFin := measure_ne_top lamLim univ
    have h₁' := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨htFin, ENNReal.ofReal_ne_top⟩) h₁
    have h₂' := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hLimFin, ENNReal.ofReal_ne_top⟩) h₂
    rw [ENNReal.toReal_add htFin ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (half_pos hε).le, hLim, ENNReal.toReal_ofReal hE.le] at h₁'
    rw [ENNReal.toReal_add hLimFin ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (half_pos hε).le, hLim, ENNReal.toReal_ofReal hE.le] at h₂'
    rw [Real.dist_eq, abs_lt]
    change -ε < (lam t univ).toReal - E ∧ (lam t univ).toReal - E < ε
    constructor <;> linarith
  exact exists_positive_compact_mass_of_stable_collar_covers μ lam hac hTV hE hd hK cyl hCard hMeas
    hmass hExit StableCompact hStable
    (exists_stable_collar_covers_of_ray_geometry φ q hq hunit μ hArea ENNReal.ofReal_ne_top _
      hUnion StableCompact hStable hGeom)

end Thurston