module

public import Thurston.Topology.SerialBridge

@[expose] public section

open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Thurston

/-- A coordinate disc containing only its own marked centre restricts
to a conformal puncture chart in the complement of the marks. -/
theorem exists_puncturedMarkedCusp
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] (U : Opens X)
    (e : OpenPartialHomeomorph ℂ X) {r : ℝ} (hr : 0 < r)
    (hSource : ball (0 : ℂ) r ⊆ e.source)
    (hHol : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e (ball (0 : ℂ) r))
    (hAvoid : MapsTo e (ball (0 : ℂ) r \ {0}) U) :
    ∃ f : ℂ → U,
      (∀ z ∈ ball (0 : ℂ) r \ {0}, (f z : X) = e z) ∧
      (∀ z ∈ ball (0 : ℂ) r \ {0}, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f z) ∧
      InjOn f (ball (0 : ℂ) r \ {0}) := by
  let z₀ : ℂ := ((r / 2 : ℝ) : ℂ)
  have hz0 : z₀ ∈ ball (0 : ℂ) r \ {0} := by
    refine ⟨mem_ball_zero_iff.2 ?_, ?_⟩
    · simpa only [z₀, Complex.norm_real, Real.norm_of_nonneg (half_pos hr).le] using half_lt_self hr
    · intro h
      exact (Complex.ofReal_ne_zero.2 (half_pos hr).ne') (mem_singleton_iff.1 h)
  let f := codRestrictOpens U e ⟨e z₀, hAvoid hz0⟩
  have hRead (z : ℂ) (hz : z ∈ ball (0 : ℂ) r \ {0}) : (f z : X) = e z :=
    val_codRestrictOpens (hAvoid hz)
  refine ⟨f, hRead, ?_, ?_⟩
  · intro z hz
    exact mdifferentiableAt_codRestrictOpens _ (isOpen_ball.sdiff isClosed_singleton)
      (fun _ hw => hAvoid hw) hz ((hHol z hz.1).mdifferentiableAt (isOpen_ball.mem_nhds hz.1))
  · intro z hz w hw h
    exact e.injOn (hSource hz.1) (hSource hw.1)
      ((hRead z hz).symm.trans ((congrArg Subtype.val h).trans (hRead w hw)))

end Thurston

