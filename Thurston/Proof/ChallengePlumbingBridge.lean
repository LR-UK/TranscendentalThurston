module

public import Thurston.Challenge.ClassicalInputs
public import Thurston.Levy.BufferedPlumbingNeck

@[expose] public section

open Set Function Filter Metric Topology
open scoped Manifold ContDiff

namespace TranscendentalThurston

universe u

/-- A round conformal annulus specified using differentiability on its
domain is a native conformal annulus with the same coordinate map. -/
def ConformalAnnulus.toNative {X : ConformalSurface.{u}} (B : ConformalAnnulus X) :
    Thurston.ConfAnnulus X.carrier :=
  { r₁ := B.innerRadius
    r₂ := B.outerRadius
    pos := B.inner_pos
    lt := B.radii_lt
    e := B.embedding
    inj := B.injective
    holo := fun z hz => (B.holomorphic z hz).mdifferentiableAt
      ((LiZhongQC.isOpen_annulus _ _).mem_nhds hz) }

@[simp]
theorem ConformalAnnulus.toNative_mod {X : ConformalSurface.{u}} (B : ConformalAnnulus X) :
    B.toNative.mod = B.modulus := by
  rw [Thurston.ConfAnnulus.mod_eq]
  rfl

variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S]
  {P : SurfacePredicates.{u}} {X : ℕ → MarkedSurface P S}

/-- The logarithmic lengths of the buffered necks tend to infinity as
the plumbing parameters tend to zero. -/
theorem PlumbingNeck.tendsto_bufferedLength (N : PlumbingNeck P X) :
    Tendsto (fun n => Real.log ((N.annulus n).outerRadius / (4 * (N.annulus n).innerRadius)))
      atTop atTop := by
  have hr (n : ℕ) : 0 < ‖N.parameter n‖ := by
    have h := (N.annulus n).inner_pos
    rw [N.inner_radius n] at h
    exact (div_pos_iff_of_pos_right N.cutoff_pos).1 h
  have hNorm : Tendsto (fun n => ‖N.parameter n‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, norm_zero] using
      (continuous_norm.continuousAt.tendsto.comp N.pinches)
  have hEq (n : ℕ) : (N.annulus n).outerRadius / (4 * (N.annulus n).innerRadius) =
      N.cutoff ^ 2 / (4 * ‖N.parameter n‖) := by
    rw [N.outer_radius, N.inner_radius]
    field_simp [(hr n).ne', N.cutoff_pos.ne']
    <;> ring
  simpa only [hEq] using Thurston.tendsto_buffered_plumbing_length N.cutoff_pos hr hNorm

/-- The central round collar of a pinching neck has the native buffered
coordinates. Its rescaling agrees with the original embedding. -/
theorem PlumbingNeck.eventually_buffered (N : PlumbingNeck P X) :
    ∀ᶠ n in atTop, ∃ B : Thurston.ConfAnnulus (X n).surface.carrier,
      let D := (N.annulus n).toNative
      let L := Real.log (D.r₂ / (4 * D.r₁))
      0 < L ∧
      (∀ z : ℂ, B.e z = D.e ((((2 * D.r₁ : ℝ) : ℂ)) * z)) ∧
      closedBall (0 : ℂ) (Real.exp L) \ ball 0 1 ⊆ B.dom ∧
      ∀ z : ℂ, ‖z‖ = 1 ∨ ‖z‖ = Real.exp L →
        closedBall z ((1 / 4 : ℝ) * ‖z‖) ⊆ B.dom := by
  have hLength : ∀ᶠ n in atTop, 0 < Real.log
      ((N.annulus n).outerRadius / (4 * (N.annulus n).innerRadius)) :=
    N.tendsto_bufferedLength.eventually (eventually_gt_atTop (0 : ℝ))
  filter_upwards [hLength] with n hn
  let D := (N.annulus n).toNative
  have hDen : 0 < 4 * D.r₁ := mul_pos (by norm_num) D.pos
  have hR : 0 < D.r₂ / (4 * D.r₁) := div_pos (D.pos.trans D.lt) hDen
  have hLog : 0 < Real.log (D.r₂ / (4 * D.r₁)) := hn
  have hGap : 4 * D.r₁ < D.r₂ := by
    apply (one_lt_div hDen).1
    by_contra! h
    exact (not_le_of_gt hLog) (Real.log_nonpos hR.le h)
  have hExp : Real.exp (Real.log ((N.annulus n).toNative.r₂ /
      (4 * (N.annulus n).toNative.r₁))) = D.r₂ / (4 * D.r₁) := Real.exp_log hR
  obtain ⟨B, _, _, hMap, hCollar, hBuff⟩ := D.exists_buffered_neck hGap
  refine ⟨B, hn, hMap, ?_, ?_⟩
  · simpa only [hExp] using hCollar
  · simpa only [hExp] using hBuff

end TranscendentalThurston

