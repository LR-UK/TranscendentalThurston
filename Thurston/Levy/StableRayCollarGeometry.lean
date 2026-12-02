module

public import Thurston.Levy.StableOmissionInMarking
public import Thurston.Levy.StableSubsequenceConcentration

@[expose] public section

/-! # Geometric input from stable degeneration and its area consequence -/

open Set Filter Function Topology Metric MeasureTheory LiZhongQC
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Thurston

variable {X : Type*} [TopologicalSpace X]
  {Y : ℝ → Type*} [∀ t, TopologicalSpace (Y t)] [∀ t, ChartedSpace ℂ (Y t)]
  [∀ t, IsManifold 𝓘(ℂ) ω (Y t)]

/-- The geometric collar and cusp placements on a subsequence of
marked surfaces converging to a stable surface. The core predicate
records compact parts of the smooth locus in the reference marking. -/
structure StableRayCollarGeometry (φ : ∀ t, X ≃ₜ Y t)
    (StableCompact : (ℕ → ℝ) → (ℕ → Set X) → Prop) (t : ℕ → ℝ) where
  collars : ℕ
  cusps : ℕ
  E : ∀ i : Fin collars, ∀ n, ConfAnnulus (Y (t n))
  length : Fin collars → ℕ → ℝ
  length_limit : ∀ i, Tendsto (length i) atTop atTop
  length_pos : ∀ i n, 0 < length i n
  buffer : Fin collars → ℝ
  buffer_pos : ∀ i, 0 < buffer i
  collar_band : ∀ i n, closedBall (0 : ℂ) (Real.exp (length i n)) \ ball 0 1 ⊆ (E i n).dom
  collar_buffer : ∀ i n z, ‖z‖ = 1 ∨ ‖z‖ = Real.exp (length i n) →
    closedBall z (buffer i * ‖z‖) ⊆ (E i n).dom
  cuspRadius : ℝ
  cuspRadius_pos : 0 < cuspRadius
  cusp : ∀ j : Fin cusps, ∀ n, ℂ → Y (t n)
  cusp_holomorphic : ∀ j n z, z ∈ ball (0 : ℂ) cuspRadius \ {0} →
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (cusp j n) z
  cusp_injective : ∀ j n, InjOn (cusp j n) (ball (0 : ℂ) cuspRadius \ {0})
  compact_cover : ∀ T ≥ (1 : ℝ), ∀ u : ℝ, 0 < u → u ≤ cuspRadius / 4 →
    ∃ K : ∀ n, Set (Y (t n)),
      StableCompact t (fun n => (φ (t n)).symm '' K n) ∧
      (∀ n, IsCompact (K n)) ∧
      ∀ᶠ n in atTop, (K n)ᶜ ⊆
        (⋃ i, (E i n).e '' annulus (Real.exp T) (Real.exp (length i n - T))) ∪
        (⋃ j, cusp j n '' (ball (0 : ℂ) u \ {0}))

variable [MeasurableSpace X] [BorelSpace X]
  [∀ t, T2Space (Y t)] [∀ t, SecondCountableTopology (Y t)] [∀ t, Nonempty (Y t)]
  [∀ t, MeasurableSpace (Y t)] [∀ t, BorelSpace (Y t)]

/-- Geometric stable convergence supplies the omitted collars and
cusps needed for mass concentration. Smallness of their omitted area
is derived for the normalized differentials. -/
theorem exists_stable_collar_covers_of_ray_geometry
    (φ : ∀ t, X ≃ₜ Y t) (q : ∀ t, Y t → ℂ → ℂ)
    (hq : ∀ t, IsHolQuadDiff (q t)) (hunit : ∀ t, quadDiffNorm (q t) ≤ 1)
    (μ : Measure X) (hArea : ∀ t, Measure.map (φ t).symm (quadAreaMeasure (q t)) = μ)
    {K₀ : ℝ≥0∞} (hK₀ : K₀ ≠ ⊤)
    (U : ℝ → Set X)
    (hU : ∀ᶠ t in atTop, U t = (φ t).symm '' longMaximalFlatCylinderRegion (q t) K₀)
    (StableCompact : (ℕ → ℝ) → (ℕ → Set X) → Prop)
    (hStable : ∀ t K σ, StrictMono σ → StableCompact t K → StableCompact (t ∘ σ) (K ∘ σ))
    (hGeom : ∀ t : ℕ → ℝ, Tendsto t atTop atTop →
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ Nonempty (StableRayCollarGeometry φ StableCompact (t ∘ σ))) :
    ∀ t : ℕ → ℝ, Tendsto t atTop atTop →
      ∃ (σ : ℕ → ℕ) (C : ℝ → ℕ → Set X), StrictMono σ ∧
        (∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 1 ≤ T ∧
          ∀ᶠ n in atTop, μ (C T n \ U (t (σ n))) < ENNReal.ofReal ε) ∧
        ∀ T : ℝ, 1 ≤ T → ∀ ε : ℝ, 0 < ε →
          ∃ (K P : ℕ → Set X), (∀ n, MeasurableSet (K n)) ∧ StableCompact (t ∘ σ) K ∧
            ∀ᶠ n in atTop, (U (t (σ n)))ᶜ \ K n ⊆ (C T n \ U (t (σ n))) ∪ P n ∧
              μ (P n) < ENNReal.ofReal ε := by
  intro t ht
  obtain ⟨σ, hσ, ⟨G⟩⟩ := hGeom t ht
  let s := t ∘ σ
  let W (n : ℕ) := (φ (s n)).symm '' longMaximalFlatCylinderRegion (q (s n)) K₀
  let D (T : ℝ) (n : ℕ) := (φ (s n)).symm ''
    (⋃ i, (G.E i n).e '' annulus (Real.exp T) (Real.exp (G.length i n - T)))
  obtain ⟨τ, hτ, hCollars, hCore⟩ := exists_stable_omission_in_marking
    (fun n => φ (s n)) (fun n => q (s n)) (fun n => hq (s n)) (fun n => hunit (s n)) μ
    (fun n => hArea (s n)) G.E G.length G.length_limit G.length_pos G.buffer G.buffer_pos
    G.collar_band G.collar_buffer G.cuspRadius_pos G.cusp G.cusp_holomorphic G.cusp_injective
    (fun K => StableCompact s (fun n => (φ (s n)).symm '' K n)) G.compact_cover hK₀
  have hEq : ∀ᶠ n in atTop, U (s (τ n)) = W (τ n) :=
    (((ht.comp hσ.tendsto_atTop).comp hτ.tendsto_atTop).eventually hU)
  refine ⟨σ ∘ τ, fun T n => D T (τ n), hσ.comp hτ, ?_, ?_⟩
  · intro ε hε
    obtain ⟨T, hT, hSmall⟩ := hCollars ε hε
    refine ⟨T, hT, ?_⟩
    filter_upwards [hEq, hSmall] with n he hs
    change μ (D T (τ n) \ U (s (τ n))) < _
    rwa [he]
  · intro T hT ε hε
    obtain ⟨K, P, hS, hMeas, hSmall⟩ := hCore T hT ε hε
    refine ⟨fun n => (φ (s (τ n))).symm '' K (τ n), P, hMeas, hStable s _ τ hτ hS, ?_⟩
    filter_upwards [hEq, hSmall] with n he hs
    change (U (s (τ n)))ᶜ \ ((φ (s (τ n))).symm '' K (τ n)) ⊆
      (D T (τ n) \ U (s (τ n))) ∪ P n ∧ _
    rwa [he]

end Thurston