module

public import Thurston.Analysis.OneSheetFromProjectedMass

@[expose] public section

/-! # Uniform inverse-sheet area on a sequence of placed charts -/

open Set Filter Function Topology Metric MeasureTheory LiZhongQC
open scoped Manifold ContDiff ENNReal
noncomputable section

namespace Thurston

/-- A fixed-region compact tightness estimate and positive projected
area on buffered charts give one actual inverse branch at each late
stage, with a uniform positive area lower bound. -/
theorem exists_eventual_inverse_sheets_with_uniform_area
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Nonempty Y]
    {X' Y' : ℕ → Type*} [∀ n, TopologicalSpace (X' n)] [∀ n, TopologicalSpace (Y' n)]
    [∀ n, T2Space (X' n)] [∀ n, SecondCountableTopology (X' n)] [∀ n, Nonempty (X' n)]
    [∀ n, ChartedSpace ℂ (X' n)] [∀ n, ChartedSpace ℂ (Y' n)]
    [∀ n, IsManifold 𝓘(ℂ) ω (X' n)] [∀ n, IsManifold 𝓘(ℂ) ω (Y' n)]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    [∀ n, MeasurableSpace (X' n)] [∀ n, BorelSpace (X' n)]
    [∀ n, MeasurableSpace (Y' n)] [∀ n, BorelSpace (Y' n)]
    (ψ : ∀ n, X ≃ₜ X' n) (φ : ∀ n, Y ≃ₜ Y' n)
    {G : X → Y} {G' : ∀ n, X' n → Y' n} {V : Set X} (hV : MeasurableSet V)
    (hG : ContinuousOn G V) (hInj : ∀ x ∈ V, ∃ U ∈ 𝓝 x, InjOn G U)
    (hComm : ∀ n, ∀ x ∈ V, G' n (ψ n x) = φ n (G x))
    {V' : ∀ n, Set (X' n)} (hV' : ∀ n, IsOpen (V' n)) (hMaps : ∀ n, MapsTo (ψ n) V (V' n))
    (hCov : ∀ n, IsCoveringMap (fun x : V' n => G' n x))
    (hG' : ∀ n, ∀ x ∈ V' n, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (G' n) x)
    {r : ∀ n, X' n → ℂ → ℂ} (hr : ∀ n, IsHolQuadDiff (r n))
    (hrf : ∀ n, quadDiffNorm (r n) ≠ ⊤)
    {z₀ : ℂ} {R₀ R₁ R₂ : ℝ} (h₀ : 0 < R₀) (h₁ : R₀ < R₁) (h₂ : R₁ < R₂)
    (e : ∀ n, ℂ → Y' n)
    (he : ∀ n, ∀ z ∈ ball z₀ R₂, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (e n) z)
    (hei : ∀ n, InjOn (e n) (ball z₀ R₂))
    (hW : ∀ n, MeasurableSet (e n '' ball z₀ R₀))
    {a : ℝ} (ha : 0 < a)
    (hMass : ∀ᶠ n in atTop, ENNReal.ofReal (2 * a) ≤
      rayProjectedArea G V (Measure.map (ψ n).symm (quadAreaMeasure (r n)))
        ((φ n).symm '' (e n '' ball z₀ R₀)))
    (hTight : ∃ K ⊆ V, IsCompact K ∧ ∀ᶠ n in atTop,
      Measure.map (ψ n).symm (quadAreaMeasure (r n)) Kᶜ ≤ ENNReal.ofReal a) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, ∃ b : ℂ → X' n,
      MapsTo b (ball z₀ R₂) (V' n) ∧ InjOn b (ball z₀ R₂) ∧
      (∀ z ∈ ball z₀ R₂, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) b z) ∧
      EqOn (G' n ∘ b) (e n) (ball z₀ R₂) ∧
      ε ≤ (quadAreaMeasure (r n)).real (b '' ball z₀ R₁) := by
  obtain ⟨K, hKV, hK, hTail⟩ := hTight
  obtain ⟨N, hN⟩ := exists_ncard_fibre_le hK (fun x hx => hInj x (hKV hx))
  let C := (Real.pi * ((R₁ - R₀) / 2) ^ 2)⁻¹
  have hC : 0 < C := by dsimp [C]; positivity
  have hVol : 0 < volume.real (ball z₀ R₀) :=
    ENNReal.toReal_pos (measure_ball_pos volume z₀ h₀).ne' measure_ball_lt_top.ne
  refine ⟨a / (2 * (N + 1) * C * volume.real (ball z₀ R₀)), by positivity, ?_⟩
  filter_upwards [hMass, hTail] with n hn ht
  have hCount := fibre_bound_of_commuting_markings (ψ n) (φ n) (fun x hx => hComm n x (hKV hx))
    (N := N + 1) (fun y => ⟨(hN y).1, (hN y).2.trans (Nat.le_succ N)⟩)
  have hK' : ψ n '' K ⊆ V' n := image_subset_iff.2 (fun x hx => hMaps n (hKV hx))
  simpa only [C, Nat.cast_succ, Nat.cast_add, Nat.cast_one] using
    exists_definite_sheet_from_projected_chart_mass (ψ n) (φ n) hV hG hK hKV (hComm n)
      (hV' n) hK' (hCov n) (hG' n) (Nat.succ_pos N) hCount (hr n) (hrf n)
      h₀ h₁ h₂ (he n) (hei n) (hW n) ha hn ht

end Thurston

