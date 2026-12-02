module

public import Thurston.Levy.SurfaceCuspArea
public import Thurston.Analysis.IntegrablePoleAt

@[expose] public section

/-! # Uniform cusp-area control from an actual conformal puncture chart -/

open Set Metric MeasureTheory LiZhongQC
open scoped ENNReal ContDiff Manifold
noncomputable section

namespace Thurston

/-- The coefficient of a finite-area quadratic differential in a
puncture chart extends to the centre with at most a simple pole. -/
theorem exists_simple_pole_of_finite_area_puncture_chart_at
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    [SecondCountableTopology Y] [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y]
    {q : Y → ℂ → ℂ} (hq : IsHolQuadDiff q) (hfin : quadDiffNorm q ≠ ⊤)
    {p : ℂ} {R : ℝ} (hR : 0 < R)
    {e : ℂ → Y} (he : ∀ z ∈ ball p R \ {p}, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e z)
    (hei : InjOn e (ball p R \ {p})) :
    ∃ (a : ℂ) (g : ℂ → ℂ), DifferentiableOn ℂ g (ball p R) ∧
      ∀ z ∈ ball p R \ {p}, pbQD q e z z = a / (z - p) + g z := by
  let D := ball p R \ {p}
  let F (z : ℂ) := pbQD q e z z
  have hD : IsOpen D := isOpen_ball.sdiff isClosed_singleton
  have hF : DifferentiableOn ℂ F D := differentiableOn_pbQD_diagonal hq hD he
  have hArea : (∫⁻ z in D, ENNReal.ofReal ‖F z‖) < ⊤ := by
    have h := (quadAreaMeasure_image_eq_lintegral_pbQD hq hD he hei hD.measurableSet subset_rfl).2
    change quadAreaMeasure q (e '' D) = (∫⁻ z in D, ENNReal.ofReal ‖F z‖) at h
    rw [← h]
    calc quadAreaMeasure q (e '' D) ≤ quadAreaMeasure q univ := measure_mono (subset_univ _)
      _ < ⊤ := by rw [quadAreaMeasure_univ hq]; exact hfin.lt_top
  obtain ⟨a, g, hg, h⟩ := exists_simple_pole_of_integrable_coefficient_at hR hF hArea
  exact ⟨a, g, hg, fun z hz => h z hz⟩

/-- The simple-pole extension in a puncture chart centred at zero. -/
theorem exists_simple_pole_of_finite_area_puncture_chart
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    [SecondCountableTopology Y] [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y]
    {q : Y → ℂ → ℂ} (hq : IsHolQuadDiff q) (hfin : quadDiffNorm q ≠ ⊤)
    {R : ℝ} (hR : 0 < R)
    {e : ℂ → Y} (he : ∀ z ∈ ball (0 : ℂ) R \ {0}, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e z)
    (hei : InjOn e (ball (0 : ℂ) R \ {0})) :
    ∃ (a : ℂ) (g : ℂ → ℂ), DifferentiableOn ℂ g (ball 0 R) ∧
      ∀ z ∈ ball (0 : ℂ) R \ {0}, pbQD q e z z = a / z + g z := by
  simpa only [sub_zero] using exists_simple_pole_of_finite_area_puncture_chart_at hq hfin hR he hei

/-- Finite total area supplies the simple-pole bound for the pulled-back
coefficient. A common chart radius therefore gives uniform small-cusp
area bounds for a sequence of finite-area differentials. -/
theorem quadAreaMeasure_punctured_cusp_image_le_of_finite
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    [SecondCountableTopology Y] [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y]
    {q : Y → ℂ → ℂ} (hq : IsHolQuadDiff q) (hfin : quadDiffNorm q ≠ ⊤)
    {R u : ℝ} (hR : 0 < R) (hu : 0 < u) (huR : u ≤ R / 4)
    {e : ℂ → Y} (he : ∀ z ∈ ball (0 : ℂ) R \ {0}, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e z)
    (hei : InjOn e (ball (0 : ℂ) R \ {0})) :
    quadAreaMeasure q (e '' (ball (0 : ℂ) u \ {0})) ≤
      ENNReal.ofReal (16 * u / R) * quadDiffNorm q := by
  let D := ball (0 : ℂ) R \ {0}
  obtain ⟨a, g, hg, hPole⟩ := exists_simple_pole_of_finite_area_puncture_chart hq hfin hR he hei
  let b (z : ℂ) := a + z * g z
  have hb (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) (R / 2)) : AnalyticAt ℂ b z := by
    have hz' : z ∈ ball (0 : ℂ) R :=
      closedBall_subset_ball (by linarith) hz
    exact analyticAt_const.add (analyticAt_id.mul (hg.analyticAt (isOpen_ball.mem_nhds hz')))
  have hsub : ball (0 : ℂ) (R / 2) \ {0} ⊆ D :=
    fun _ hz => ⟨ball_subset_ball (by linarith) hz.1, hz.2⟩
  have hcoeff (z : ℂ) (hz : z ∈ ball (0 : ℂ) (R / 2) \ {0}) :
      pbQD q e z z = b z / z := by
    rw [hPole z (hsub hz)]
    have hn : z ≠ 0 := hz.2
    dsimp [b]
    field_simp
  have h := quadAreaMeasure_punctured_cusp_image_le hq (half_pos hR) hu
    (by linarith : u ≤ (R / 2) / 2) (fun z hz => he z (hsub hz)) (hei.mono hsub) hb hcoeff
  rwa [show 8 * u / (R / 2) = 16 * u / R by ring] at h

end Thurston
