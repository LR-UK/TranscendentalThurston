module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-! # Chart invariance and scaling of flat variations -/

open Filter Set Topology
open scoped ContDiff

namespace Thurston

/-- The absolute horizontal and vertical components of a square root
are independent of the choice of sign. -/
theorem abs_components_eq_of_sq_eq {z w : ℂ} (h : z ^ 2 = w ^ 2) :
    |z.re| = |w.re| ∧ |z.im| = |w.im| := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h <;> simp [h]

/-- Quadratic-differential covariance and the velocity chain rule
give invariance of both transverse speeds. -/
theorem flat_speeds_eq_of_chart_transition
    {b c d v w : ℂ}
    (h : b ^ 2 = c ^ 2 * d ^ 2) (hv : w = d * v) :
    |(b * v).re| = |(c * w).re| ∧ |(b * v).im| = |(c * w).im| := by
  apply abs_components_eq_of_sq_eq
  rw [mul_pow, mul_pow, h, hv, mul_pow, mul_assoc]

/-- An affine stretch in natural coordinates multiplies the two
transverse speeds by its two real scale factors. -/
theorem flat_speeds_of_affine_stretch
    {f g : ℝ → ℂ} {x a b : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hRe : (fun u => (g u).re) =ᶠ[𝓝 x] fun u => a * (f u).re)
    (hIm : (fun u => (g u).im) =ᶠ[𝓝 x] fun u => b * (f u).im) :
    |(deriv g x).re| = a * |(deriv f x).re| ∧
      |(deriv g x).im| = b * |(deriv f x).im| := by
  have hFr : HasDerivAt (fun u => (f u).re) (deriv f x).re x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hf.hasDerivAt
  have hFi : HasDerivAt (fun u => (f u).im) (deriv f x).im x :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hf.hasDerivAt
  have hGr : HasDerivAt (fun u => (g u).re) (deriv g x).re x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hg.hasDerivAt
  have hGi : HasDerivAt (fun u => (g u).im) (deriv g x).im x :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hg.hasDerivAt
  have hr : (deriv g x).re = a * (deriv f x).re :=
    hGr.deriv.symm.trans (hRe.deriv_eq.trans (hFr.const_mul a).deriv)
  have hi : (deriv g x).im = b * (deriv f x).im :=
    hGi.deriv.symm.trans (hIm.deriv_eq.trans (hFi.const_mul b).deriv)
  rw [hr, hi, abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  exact ⟨rfl, rfl⟩

/-- Differentiating the real-affine identity in natural coordinates
gives the scaled speeds in the original holomorphic charts. -/
theorem flat_speeds_of_natural_coordinate_stretch
    {p r : ℂ → ℂ} {z w : ℝ → ℂ} {x a b : ℝ} {u v : ℂ}
    (hp : DifferentiableAt ℂ p (z x)) (hr : DifferentiableAt ℂ r (w x))
    (hz : DifferentiableAt ℝ z x) (hw : DifferentiableAt ℝ w x)
    (hu : u ^ 2 = deriv p (z x) ^ 2) (hv : v ^ 2 = deriv r (w x) ^ 2)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hRe : (fun t => (r (w t)).re) =ᶠ[𝓝 x] fun t => a * (p (z t)).re)
    (hIm : (fun t => (r (w t)).im) =ᶠ[𝓝 x] fun t => b * (p (z t)).im) :
    |(v * deriv w x).re| = a * |(u * deriv z x).re| ∧
      |(v * deriv w x).im| = b * |(u * deriv z x).im| := by
  have hP : HasDerivAt (p ∘ z) (deriv p (z x) * deriv z x) x := by
    have h := hp.hasDerivAt.scomp x hz.hasDerivAt
    change HasDerivAt (p ∘ z) (deriv z x * deriv p (z x)) x at h
    simpa only [mul_comm (deriv z x)] using h
  have hR : HasDerivAt (r ∘ w) (deriv r (w x) * deriv w x) x := by
    have h := hr.hasDerivAt.scomp x hw.hasDerivAt
    change HasDerivAt (r ∘ w) (deriv w x * deriv r (w x)) x at h
    simpa only [mul_comm (deriv w x)] using h
  obtain ⟨hHr, hVr⟩ := flat_speeds_of_affine_stretch hP.differentiableAt hR.differentiableAt ha hb hRe hIm
  rw [hP.deriv, hR.deriv] at hHr hVr
  have hU : (u * deriv z x) ^ 2 = (deriv p (z x) * deriv z x) ^ 2 := by
    simp only [mul_pow, hu]
  have hV : (v * deriv w x) ^ 2 = (deriv r (w x) * deriv w x) ^ 2 := by
    simp only [mul_pow, hv]
  obtain ⟨hUr, hUi⟩ := abs_components_eq_of_sq_eq hU
  obtain ⟨hVr', hVi'⟩ := abs_components_eq_of_sq_eq hV
  exact ⟨hVr'.trans (hHr.trans (congrArg (a * ·) hUr.symm)),
    hVi'.trans (hVr.trans (congrArg (b * ·) hUi.symm))⟩

end Thurston
