module

public import LiZhongQC.Ch01.S06_C1Quasiconformal
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

@[expose] public section

/-! # Total transformation laws for the complex dilatation

Li–Zhong §6.5 gives `μ_{T∘F} = μ_F` and `μ_{g∘T} = (μ_g ∘ T) · conj T'/T'` for conformal `T` at
points where `F`, resp. `g`, is real-differentiable. Here these laws hold at **every** point,
provided `T` has a nonzero strict complex derivative there. Where the map is not differentiable,
neither is the composite, because `T` has a holomorphic local inverse. Both dilatations are then
`0`, since `complexDilatation` is `dzbar / dz` computed from `fderiv ℝ`, which is `0` off the
differentiability set.

These laws make the Beltrami coefficient of a map between Riemann surfaces independent of the
chart choices pointwise, not merely almost everywhere.
-/

open Filter Function Complex LiZhongQC
open scoped Topology ComplexConjugate

namespace Thurston

theorem complexDilatation_of_not_differentiableAt {f : ℂ → ℂ} {z : ℂ}
    (h : ¬ DifferentiableAt ℝ f z) : complexDilatation f z = 0 := by
  simp [complexDilatation, dz, dzbar, fderiv_zero_of_not_differentiableAt h]

/-- If `g ∘ T` is real-differentiable at `z` and `T` has a nonzero strict derivative there, then
`g` is real-differentiable at `T z`. -/
theorem differentiableAt_of_comp_right {g T : ℂ → ℂ} {z T' : ℂ} (hT : HasStrictDerivAt T T' z)
    (hT' : T' ≠ 0) (h : DifferentiableAt ℝ (g ∘ T) z) : DifferentiableAt ℝ g (T z) := by
  set L := hT.localInverse T T' z hT' with hLdef
  have hL : HasStrictDerivAt L T'⁻¹ (T z) := hT.to_localInverse hT'
  have hLz : L (T z) = z := (hT.eventually_left_inverse hT').self_of_nhds
  have hgeq : (g ∘ T) ∘ L =ᶠ[𝓝 (T z)] g :=
    (hT.eventually_right_inverse hT').mono fun w hw => congrArg g hw
  have hd : DifferentiableAt ℝ ((g ∘ T) ∘ L) (T z) := by
    have h' : DifferentiableAt ℝ (g ∘ T) (L (T z)) := by rw [hLz]; exact h
    exact h'.comp (T z) ((HasDerivAt.differentiableAt (HasStrictDerivAt.hasDerivAt hL)).restrictScalars ℝ)
  exact hd.congr_of_eventuallyEq hgeq.symm

/-- If `T ∘ F` is real-differentiable at `z`, `F` is continuous at `z` and `T` has a nonzero strict
derivative at `F z`, then `F` is real-differentiable at `z`. -/
theorem differentiableAt_of_comp_left {F T : ℂ → ℂ} {z T' : ℂ} (hT : HasStrictDerivAt T T' (F z))
    (hT' : T' ≠ 0) (hF : ContinuousAt F z) (h : DifferentiableAt ℝ (T ∘ F) z) :
    DifferentiableAt ℝ F z := by
  set L := hT.localInverse T T' (F z) hT' with hLdef
  have hL : HasStrictDerivAt L T'⁻¹ (T (F z)) := hT.to_localInverse hT'
  have hFeq : L ∘ (T ∘ F) =ᶠ[𝓝 z] F :=
    (hF.eventually (hT.eventually_left_inverse hT')).mono fun w hw => hw
  have hd : DifferentiableAt ℝ (L ∘ (T ∘ F)) z :=
    ((HasDerivAt.differentiableAt (HasStrictDerivAt.hasDerivAt hL)).restrictScalars ℝ).comp z h
  exact hd.congr_of_eventuallyEq hFeq.symm

/-- **Right law, total form.** `μ_{g∘T}(z) = μ_g(T z) · conj T'(z) / T'(z)`. -/
theorem complexDilatation_comp_right {g T : ℂ → ℂ} {z T' : ℂ} (hT : HasStrictDerivAt T T' z)
    (hT' : T' ≠ 0) :
    complexDilatation (g ∘ T) z = complexDilatation g (T z) * (conj (deriv T z) / deriv T z) := by
  by_cases hg : DifferentiableAt ℝ g (T z)
  · exact complexDilatation_comp_conformal_right (HasDerivAt.differentiableAt (HasStrictDerivAt.hasDerivAt hT))
      (by rw [(HasStrictDerivAt.hasDerivAt hT).deriv]; exact hT') hg
  · have h1 : ¬ DifferentiableAt ℝ (g ∘ T) z := fun h => hg (differentiableAt_of_comp_right hT hT' h)
    rw [complexDilatation_of_not_differentiableAt h1, complexDilatation_of_not_differentiableAt hg,
      zero_mul]

/-- **Left law, total form.** `μ_{T∘F}(z) = μ_F(z)` for `F` continuous at `z`. -/
theorem complexDilatation_comp_left {F T : ℂ → ℂ} {z T' : ℂ} (hT : HasStrictDerivAt T T' (F z))
    (hT' : T' ≠ 0) (hF : ContinuousAt F z) :
    complexDilatation (T ∘ F) z = complexDilatation F z := by
  by_cases hFd : DifferentiableAt ℝ F z
  · exact complexDilatation_comp_conformal_left hFd (HasDerivAt.differentiableAt (HasStrictDerivAt.hasDerivAt hT))
      (by rw [(HasStrictDerivAt.hasDerivAt hT).deriv]; exact hT')
  · have h1 : ¬ DifferentiableAt ℝ (T ∘ F) z := fun h =>
      hFd (differentiableAt_of_comp_left hT hT' hF h)
    rw [complexDilatation_of_not_differentiableAt h1, complexDilatation_of_not_differentiableAt hFd]

/-- The complex dilatation only depends on the germ of the map. -/
theorem complexDilatation_congr {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) :
    complexDilatation f z = complexDilatation g z := by
  simp only [complexDilatation, dz, dzbar, h.fderiv_eq]

/-- The complex dilatation of any map is measurable. -/
theorem measurable_complexDilatation (f : ℂ → ℂ) : Measurable (complexDilatation f) := by
  have h := measurable_fderiv ℝ f
  have h1 : Measurable fun z => fderiv ℝ f z 1 := measurable_fderiv_apply_const ℝ f 1
  have hI : Measurable fun z => fderiv ℝ f z I := measurable_fderiv_apply_const ℝ f I
  unfold complexDilatation dz dzbar
  exact ((h1.add (measurable_const.mul hI)).div_const 2).div
    ((h1.sub (measurable_const.mul hI)).div_const 2)

end Thurston
