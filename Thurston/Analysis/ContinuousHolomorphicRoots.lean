module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Complex.RemovableSingularity

@[expose] public section

/-! # The holomorphy of continuous local roots -/

open Set Filter Topology Function

namespace Thurston

/-- Away from its zero, a continuous function whose positive power
is holomorphic is itself holomorphic. -/
theorem differentiableAt_of_differentiableAt_pow
    {F : ℂ → ℂ} {z : ℂ} {n : ℕ} (hn : n ≠ 0)
    (hc : ContinuousAt F z) (hF : F z ≠ 0)
    (hd : DifferentiableAt ℂ (fun w => F w ^ n) z) : DifferentiableAt ℂ F z := by
  let p (w : ℂ) := w ^ n
  let d : ℂ := n * F z ^ (n - 1)
  have hp : HasStrictDerivAt p d (F z) := hasStrictDerivAt_pow n _
  have hd₀ : d ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 hn) (pow_ne_zero _ hF)
  let v := hp.localInverse p d (F z) hd₀
  have hv : DifferentiableAt ℂ v (p (F z)) :=
    (hp.to_localInverse hd₀).hasDerivAt.differentiableAt
  have he : v ∘ (p ∘ F) =ᶠ[𝓝 z] F := hc.eventually (hp.eventually_left_inverse hd₀)
  exact (hv.comp z hd).congr_of_eventuallyEq he.symm

/-- If a continuous injective function has a holomorphic positive
power on an open set, it is holomorphic there, including at its zero. -/
theorem differentiableOn_of_differentiableOn_pow
    {F : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) {n : ℕ} (hn : n ≠ 0)
    (hc : ContinuousOn F U) (hi : InjOn F U)
    (hd : DifferentiableOn ℂ (fun w => F w ^ n) U) : DifferentiableOn ℂ F U := by
  have hnonzero (z : ℂ) (hz : z ∈ U) (hF : F z ≠ 0) : DifferentiableAt ℂ F z :=
    differentiableAt_of_differentiableAt_pow hn (hc.continuousAt (hU.mem_nhds hz)) hF
      (hd.differentiableAt (hU.mem_nhds hz))
  intro z hz
  by_cases hF : F z = 0
  · have hN := hU.mem_nhds hz
    have hcomp : DifferentiableOn ℂ F (U \ {z}) := fun w hw =>
      (hnonzero w hw.1 (fun h => hw.2 (hi hw.1 hz (h.trans hF.symm)))).differentiableWithinAt
    exact (Complex.differentiableOn_compl_singleton_and_continuousAt_iff hN).1
      ⟨hcomp, hc.continuousAt hN⟩ z hz
  · exact (hnonzero z hz hF).differentiableWithinAt

end Thurston
