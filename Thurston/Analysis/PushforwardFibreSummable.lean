module

public import Thurston.Analysis.PushforwardHolomorphic

@[expose] public section

/-! # Absolute convergence of the quadratic pushforward on each actual fibre -/

open Set Filter Topology Function Metric MeasureTheory LiZhongQC
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

variable {Y X : Type*} [TopologicalSpace Y] [SecondCountableTopology Y]
  [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
  [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

/-- Finite total area implies absolute summability at every point of an
actual holomorphic covering fibre, using a smaller concentric disc. -/
theorem summable_norm_pushforwardQDTerm {q : Y → ℂ → ℂ} (hq : IsHolQuadDiff q)
    (hfin : quadDiffNorm q ≠ ⊤) {G : Y → X} {V : Set Y} (hV : IsOpen V)
    (hcov : IsCoveringMap (fun y : V => G y))
    (hG : ∀ y ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G y)
    (a : X) {z : ℂ} (hz : z ∈ (chartAt ℂ a).target) :
    Summable (fun y : (fun y : V => G y) ⁻¹' {(chartAt ℂ a).symm z} => ‖pushforwardQDTerm q G a y.1‖) := by
  classical
  obtain ⟨R, hR, hD⟩ := Metric.mem_nhds_iff.1 ((chartAt ℂ a).open_target.mem_nhds hz)
  let D := ball z R
  let u := (chartAt ℂ a).symm
  let I := (fun y : V => G y) ⁻¹' {u z}
  have hzc : z ∈ D := mem_ball_self hR
  haveI : Countable I := hcov.countable_fibre (u z)
  obtain ⟨b, hb, hbi, hd, hU, -⟩ :=
    exists_pushforwardQD_eq_tsum_pbQD_on_ball (q := q) hV hcov hG a hR hD
  let F : I → I := fun j => ⟨⟨b j z, (hb j z hzc).1⟩, (hb j z hzc).2.2⟩
  have hFi : Injective F := by
    intro i j e
    by_contra hij
    have he := congrArg (fun w : I => (w.1 : Y)) e
    have hfirst : b i z ∈ b i '' D := mem_image_of_mem _ hzc
    exact Set.disjoint_left.1 (hd hij) hfirst ⟨z, hzc, he.symm⟩
  have hFs : Surjective F := by
    intro w
    have hw : (w.1 : Y) ∈ V ∩ G ⁻¹' (u '' D) := ⟨w.1.2, z, hzc, w.2.symm⟩
    rw [← hU] at hw
    obtain ⟨i, t, ht, he⟩ := mem_iUnion.1 hw
    have hu : u t = u z := ((hb i t ht).2.2).symm.trans ((congrArg G he).trans w.2)
    have htz : t = z := u.injOn (hD ht) hz hu
    subst t
    exact ⟨i, Subtype.ext (Subtype.ext he)⟩
  let E : I ≃ I := Equiv.ofBijective F ⟨hFi, hFs⟩
  let Q (j : I) (w : ℂ) := pbQD q (b j) w w
  have hcoef (j : I) : Q j z = pushforwardQDTerm q G a (E j).1 := by
    have hproj : G ∘ b j =ᶠ[𝓝 z] u := by
      filter_upwards [isOpen_ball.mem_nhds hzc] with w hw
      exact (hb j w hw).2.2
    exact pbQD_diagonal_eq_pushforwardQDTerm q a hz (hb j z hzc).2.1
      (hG _ (hb j z hzc).1) hproj
  let L (j : I) := ∫⁻ w in D, ‖Q j w‖ₑ
  have hF : (∑' j, L j) ≠ ⊤ := by
    apply ne_top_of_le_ne_top hfin
    have hd' j w hw := (hb j w hw).2.1
    simpa only [L, Q, ofReal_norm] using
      tsum_lintegral_pbQD_le_quadDiffNorm hq b (fun _ => isOpen_ball) hd' hbi hd
  have hQ (j : I) : DifferentiableOn ℂ (Q j) D :=
    differentiableOn_pbQD_diagonal hq isOpen_ball (fun w hw => (hb j w hw).2.1)
  have hmeas (j : I) : AEStronglyMeasurable (Q j) (volume.restrict D) :=
    (hQ j).continuousOn.aestronglyMeasurable measurableSet_ball
  have hL (j : I) : Integrable (Q j) (volume.restrict D) :=
    ⟨hmeas j, hasFiniteIntegral_iff_eNorm.2 ((le_tsum L j).trans_lt hF.lt_top)⟩
  let r := R / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hsmall : closedBall z r ⊆ D := fun w hw => mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 hw) (by
    dsimp [r]; linarith))
  let C := (Real.pi * r ^ 2)⁻¹
  have hv : volume.real (ball z r) = Real.pi * r ^ 2 := by
    rw [Measure.real_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hr.le, ENNReal.coe_toReal, NNReal.coe_real_pi]
    exact mul_comm _ _
  have hbnd (j : I) : ‖Q j z‖ ≤ C * (L j).toReal := by
    have hm := norm_le_setAverage_norm_ball hr (fun w hw => (hQ j).analyticOnNhd isOpen_ball w (hsmall hw))
    rw [setAverage_eq, smul_eq_mul, hv] at hm
    refine hm.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [← integral_norm_eq_lintegral_eNorm (hmeas j)]
    exact setIntegral_mono_set (hL j).norm (Eventually.of_forall fun w => norm_nonneg (Q j w))
      (Eventually.of_forall fun w hw => hsmall (ball_subset_closedBall hw))
  have hs : Summable (fun j : I => ‖Q j z‖) :=
    ((ENNReal.summable_toReal hF).mul_left C).of_norm_bounded fun j => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hbnd j
  apply (E.summable_iff).1
  exact hs.congr fun j => congrArg norm (hcoef j)

end Thurston
