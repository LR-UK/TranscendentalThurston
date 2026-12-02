module

public import Thurston.Levy.CuspMass
public import Thurston.Analysis.BranchIntrinsicArea

@[expose] public section

/-! # Small omitted flat area in actual marked cusp charts -/

open Set Metric Filter MeasureTheory LiZhongQC
open scoped Manifold ContDiff ENNReal Real

noncomputable section

namespace Thurston

/-- The flat area in the image of a small punctured disc has the cusp
bound in the actual marked surface. The pole is described by a
holomorphic numerator in that chart. -/
theorem quadAreaMeasure_punctured_cusp_image_le
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    [SecondCountableTopology Y] [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y]
    {q : Y → ℂ → ℂ} (hq : IsHolQuadDiff q)
    {R u : ℝ} (hR : 0 < R) (hu : 0 < u) (huR : u ≤ R / 2)
    {e : ℂ → Y} (he : ∀ z ∈ ball (0 : ℂ) R \ {0}, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e z)
    (hei : InjOn e (ball (0 : ℂ) R \ {0}))
    {b : ℂ → ℂ} (hb : ∀ z ∈ closedBall (0 : ℂ) R, AnalyticAt ℂ b z)
    (hcoeff : ∀ z ∈ ball (0 : ℂ) R \ {0}, pbQD q e z z = b z / z) :
    quadAreaMeasure q (e '' (ball (0 : ℂ) u \ {0})) ≤
      ENNReal.ofReal (8 * u / R) * quadDiffNorm q := by
  have harea (r : ℝ) (hr : r ≤ R) :
      quadAreaMeasure q (e '' (ball (0 : ℂ) r \ {0})) =
        ∫⁻ z in ball (0 : ℂ) r, ENNReal.ofReal (‖b z‖ / ‖z‖) := by
    have hD : IsOpen (ball (0 : ℂ) R \ {0}) := isOpen_ball.sdiff isClosed_singleton
    have hW : MeasurableSet (ball (0 : ℂ) r \ {0}) :=
      (isOpen_ball.sdiff isClosed_singleton).measurableSet
    have hsub : ball (0 : ℂ) r \ {0} ⊆ ball 0 R \ {0} :=
      fun _ hz => ⟨ball_subset_ball hr hz.1, hz.2⟩
    rw [(quadAreaMeasure_image_eq_lintegral_pbQD hq hD he hei hW hsub).2]
    have hnull : (ball (0 : ℂ) r \ {0}) =ᵐ[volume] ball (0 : ℂ) r := by
      filter_upwards [(countable_singleton (0 : ℂ)).ae_notMem volume] with z hz
      simp [hz]
    calc
      _ = ∫⁻ z in ball (0 : ℂ) r \ {0}, ENNReal.ofReal (‖b z‖ / ‖z‖) := by
        refine setLIntegral_congr_fun hW fun z hz => ?_
        rw [hcoeff z (hsub hz), norm_div]
      _ = _ := setLIntegral_congr hnull
  rw [harea u (by linarith [huR])]
  apply (cuspMass_le hR hu huR hb).trans
  rw [← harea R le_rfl]
  refine mul_le_mul' le_rfl ?_
  rw [← quadAreaMeasure_univ hq]
  exact measure_mono (subset_univ _)

end Thurston
