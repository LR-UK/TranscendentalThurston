module

public import Thurston.Levy.StableCompactComponents
public import Thurston.Analysis.ReferenceAreaFromProjectedMass

@[expose] public section

/-! # Projected and flat mass in the same normalized chart of the marked ray -/

open Set Filter Function Metric Topology MeasureTheory
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Thurston

universe u v

/-- A positive projected compact part picks a stable chart with both
positive projected mass and definite base flat area. The cap collar
geometry is retained in the same normalized placement. -/
theorem exists_positive_normalized_chart_on_marked_ray
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {Y : ℕ → Type v} [∀ n, TopologicalSpace (Y n)] [∀ n, T2Space (Y n)]
    [∀ n, ChartedSpace ℂ (Y n)] [∀ n, IsManifold 𝓘(ℂ) ω (Y n)]
    [∀ n, MeasurableSpace (Y n)] [∀ n, BorelSpace (Y n)]
    (φ : ∀ n, X ≃ₜ Y n) (t : ℕ → ℝ) (ht : Tendsto t atTop atTop)
    (K : ℕ → Set X) (G : StableCompactComponents.{u, v} (fun n => φ n '' K n))
    (lam : ℝ → Measure X) (ν μ : Measure X) [IsFiniteMeasure ν] [SigmaFinite μ]
    (hAC : ν ≪ μ) (hUnif : ∀ ε : ℝ≥0∞, 0 < ε → ∃ t₀ : ℝ, ∀ s ≥ t₀, ∀ B : Set X,
      MeasurableSet B → lam s B ≤ ν B + ε)
    (μ' : ∀ n, Measure (Y n)) (hArea : ∀ n, Measure.map (φ n).symm (μ' n) = μ)
    {a : ℝ≥0∞} (ha : 0 < a) (hMass : ∀ᶠ n in atTop, a ≤ lam (t n) (K n)) :
    letI := G.topo
    letI := G.charts
    letI := G.complex
    ∃ (j : Fin G.count) (x : G.compactPart j) (σ : ℕ → ℕ) (hσ : StrictMono σ)
      (hIn : ∀ n, (x : G.B j) ∈ ((G.places j).alongSubsequence σ hσ).core n)
      (ε b : ℝ),
      let P := ((G.places j).alongSubsequence σ hσ).rebase hIn
      let c := chartAt ℂ (x : G.B j) x
      let R := P.radius x
      let e n := P.chart n x
      StableComponentEnds P (G.ends j) ∧ 0 < ε ∧ 0 < b ∧
      (∀ n, (∀ z ∈ ball c R, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (e n) z) ∧
        InjOn (e n) (ball c R) ∧ MeasurableSet (e n '' ball c (3 * R / 4)) ∧
        ENNReal.ofReal ε ≤ lam (t (σ n)) ((φ (σ n)).symm '' (e n '' ball c (3 * R / 4))) ∧
        e n c = P.place n ⟨x, P.base_mem n⟩) ∧
      ∀ᶠ n in atTop, ENNReal.ofReal b ≤ μ' (σ n) (e n '' ball c (3 * R / 4)) := by
  classical
  let := G.topo
  let := G.charts
  let := G.complex
  obtain ⟨m, hm, hma⟩ : ∃ m : ℝ, 0 < m ∧ ENNReal.ofReal m ≤ a := by
    by_cases h : a = ⊤
    · exact ⟨1, one_pos, h ▸ le_top⟩
    · exact ⟨a.toReal, ENNReal.toReal_pos ha.ne' h, (ENNReal.ofReal_toReal h).le⟩
  let μp (n : ℕ) := Measure.map (φ n) (lam (t n))
  have hMass' : ∀ᶠ n in atTop, ENNReal.ofReal m ≤ μp n (φ n '' K n) := by
    filter_upwards [hMass] with n hn
    change ENNReal.ofReal m ≤ Measure.map (φ n) (lam (t n)) (φ n '' K n)
    rw [(φ n).measurableEmbedding.map_apply, preimage_image_eq _ (φ n).injective]
    exact hma.trans hn
  obtain ⟨j, x, σ, hσ, hIn, ε, hε, hdata⟩ :=
    exists_normalized_chart_of_positive_stable_components G.b G.places G.compactPart G.compact
      (fun n => φ n '' K n) μp G.covers hm hMass'
  let P := ((G.places j).alongSubsequence σ hσ).rebase hIn
  let c := chartAt ℂ (x : G.B j) x
  let R := P.radius x
  let e (n : ℕ) := P.chart n x
  let B (n : ℕ) := (φ (σ n)).symm '' (e n '' ball c (3 * R / 4))
  have hMeas (n : ℕ) : MeasurableSet (B n) :=
    (φ (σ n)).symm.measurableEmbedding.measurableSet_image.2 (hdata n).2.2.1
  have hMassB (n : ℕ) : ENNReal.ofReal ε ≤ lam (t (σ n)) (B n) := by
    have h := (hdata n).2.2.2.1
    change ENNReal.ofReal ε ≤ Measure.map (φ (σ n)) (lam (t (σ n))) (e n '' ball c (3 * R / 4)) at h
    rwa [(φ (σ n)).measurableEmbedding.map_apply, ← Homeomorph.image_symm] at h
  obtain ⟨b, hb, hB⟩ := eventually_reference_area_pos_of_projected_mass μ ν hAC lam hUnif
    (ht.comp hσ.tendsto_atTop) hMeas hε (Eventually.of_forall hMassB)
  have hGeom := (G.collarGeometry j).alongSubsequence σ hσ
  refine ⟨j, x, σ, hσ, hIn, ε, b, ⟨hGeom.conformal⟩, hε, hb,
    fun n => ?_, ?_⟩
  · exact ⟨(hdata n).1, (hdata n).2.1, (hdata n).2.2.1, hMassB n, (hdata n).2.2.2.2⟩
  · filter_upwards [hB] with n hn
    change ENNReal.ofReal b ≤ μ ((φ (σ n)).symm '' (e n '' ball c (3 * R / 4))) at hn
    rwa [← hArea (σ n), (φ (σ n)).symm.measurableEmbedding.map_apply,
      preimage_image_eq _ (φ (σ n)).symm.injective] at hn

end Thurston

