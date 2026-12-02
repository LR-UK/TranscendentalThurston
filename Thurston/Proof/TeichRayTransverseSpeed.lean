module

public import Thurston.Proof.TeichmullerLocalLipschitz
public import Thurston.Levy.FlatVariationCoordinates
public import Thurston.Analysis.TransversePathCharts
public import Thurston.Teichmuller.GeodesicRayCoordinates

@[expose] public section

/-! # Scaling the two transverse speeds along a marked ray -/

open Set Filter Function Topology LiZhongQC
open scoped ContDiff Manifold ENNReal

namespace Thurston

variable {X Y : Type*} [TopologicalSpace X] [T1Space X] [ConnectedSpace X]
  [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [TopologicalSpace Y] [T1Space Y] [ConnectedSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- At a finite-order zero, the value of a holomorphic quadratic
differential vanishes exactly when the order is positive. -/
theorem quadDiff_coeff_ne_zero_iff_order_eq_zero {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q)
    {x : X} {m : ℕ} (hm : IsZeroOfOrder q x m) :
    q x (chartAt ℂ x x) ≠ 0 ↔ m = 0 := by
  have hA : AnalyticAt ℂ (q x) (chartAt ℂ x x) :=
    (hq.2 x).analyticAt ((chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x))
  have hOrd := hA.analyticOrderAt_eq_zero
  constructor
  · intro h
    have h₁ := hOrd.2 h
    simpa [IsZeroOfOrder, hA.meromorphicOrderAt_eq, h₁] using hm.symm
  · rintro rfl
    apply hOrd.1
    have he : (analyticOrderAt (q x) (chartAt ℂ x x)).map (fun n : ℕ => (n : ℤ)) = 0 :=
      hA.meromorphicOrderAt_eq ▸ hm
    exact ENat.map_natCast_eq_zero.1 he

/-- The preferred chart speeds scale by the two opposite exponential
factors. At zeros both transverse speeds vanish. -/
theorem transverseSpeeds_along_teichmuller_ray
    {f : X ≃ₜ Y} {q : X → ℂ → ℂ} {r : Y → ℂ → ℂ} {t : ℝ} (ht : 0 ≤ t)
    (h : IsTeichmullerMap f q r (teichRayParameter t))
    {Γ : ℝ → X} {u : ℝ} (hΓ : ContinuousAt Γ u)
    (hDiff : DifferentiableAt ℝ (chartAt ℂ (Γ u) ∘ Γ) u) :
    let x := Γ u
    let y := f x
    let v := deriv (chartAt ℂ x ∘ Γ) u
    let w := deriv (chartAt ℂ y ∘ f ∘ Γ) u
    let q₀ := q x (chartAt ℂ x x)
    let r₀ := (Real.exp (-(2 * t)) : ℂ) * r y (chartAt ℂ y y)
    transverseSpeed r₀ w = Real.exp t * transverseSpeed q₀ v ∧
      transverseSpeed (-r₀) w = Real.exp (-t) * transverseSpeed (-q₀) v := by
  dsimp only
  let x := Γ u
  let y := f x
  let z : ℝ → ℂ := chartAt ℂ x ∘ Γ
  let w : ℝ → ℂ := chartAt ℂ y ∘ f ∘ Γ
  let F := localMapExpr f x
  let c : ℂ := (Real.exp (-t) : ℂ)
  have hc : c ^ 2 = (Real.exp (-(2 * t)) : ℂ) := by
    rw [← Complex.ofReal_pow]
    congr 1
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  by_cases hQ : IsRegularPoint q x
  · obtain ⟨_, P, R, hP, hR, hEq⟩ := h.regular x hQ
    have hCent : F (z u) = w u := (s23_h_center f x).2
    have hA : ContinuousAt F (z u) := by
      have hS := (s23_h_center f x).1
      have h₁ : ContinuousAt (f ∘ (chartAt ℂ x).symm) (z u) :=
        f.continuous.continuousAt.comp ((chartAt ℂ x).continuousAt_symm hS.1)
      exact ContinuousAt.comp (f := f ∘ (chartAt ℂ x).symm)
        ((chartAt ℂ y).continuousAt hS.2) h₁
    have hC : ContDiffAt ℝ 1 F (z u) :=
      contDiffAt_of_analytic_coordinate_comp hA
        (hCent.symm ▸ hR.1) (hCent.symm ▸ hR.2.2.1)
        ((contDiff_teichStretch (teichRayParameter t)).contDiffAt.comp _ (hP.1.contDiffAt.restrict_scalars ℝ))
        hEq
    have hz : ContinuousAt z u := hDiff.continuousAt
    have hwz : w =ᶠ[𝓝 u] F ∘ z := by
      filter_upwards [hΓ.eventually ((chartAt ℂ x).open_source.mem_nhds
        (mem_chart_source ℂ x))] with s hs
      change chartAt ℂ y (f (Γ s)) = chartAt ℂ y (f ((chartAt ℂ x).symm (chartAt ℂ x (Γ s))))
      rw [(chartAt ℂ x).left_inv hs]
    have hw : DifferentiableAt ℝ w u :=
      (hC.differentiableAt_one.comp u hDiff).congr_of_eventuallyEq hwz
    have hRel : ∀ᶠ s in 𝓝 u, R (w s) = teichStretch (teichRayParameter t) (P (z s)) := by
      filter_upwards [hwz, hz.eventually hEq] with s hs hR'
      exact (congrArg R hs).trans hR'
    have hScale : Real.exp (-t) * Real.exp (2 * t) = Real.exp t := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hRe : (fun s => (c * R (w s)).re) =ᶠ[𝓝 u] fun s => Real.exp t * (P (z s)).re := by
      filter_upwards [hRel] with s hs
      have hs' := s26u_teichStretch_real_form h.k_lt_one (P (z s))
      rw [stretch_teichRayParameter ht] at hs'
      rw [hs]
      simp only [c, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        hs'.1, ← mul_assoc, hScale]
    have hIm : (fun s => (c * R (w s)).im) =ᶠ[𝓝 u] fun s => Real.exp (-t) * (P (z s)).im := by
      filter_upwards [hRel] with s hs
      rw [hs]
      simp only [c, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        (s26u_teichStretch_real_form h.k_lt_one (P (z s))).2]
    have hD : deriv (fun z => c * R z) (w u) = c * deriv R (w u) :=
      (hR.1.differentiableAt.hasDerivAt.const_mul c).deriv
    have hS := flat_speeds_of_natural_coordinate_stretch
      hP.1.differentiableAt (hR.1.differentiableAt.const_mul c) hDiff hw rfl rfl
      (Real.exp_nonneg t) (Real.exp_nonneg (-t)) hRe hIm
    have hP' : deriv P (z u) ^ 2 = q x (chartAt ℂ x x) := hP.2.2.2.self_of_nhds
    have hR' : deriv (fun z => c * R z) (w u) ^ 2 =
        (Real.exp (-(2 * t)) : ℂ) * r y (chartAt ℂ y y) := by
      rw [hD, mul_pow, hc]
      exact congrArg ((Real.exp (-(2 * t)) : ℂ) * ·) hR.2.2.2.self_of_nhds
    refine ⟨?_, ?_⟩
    · change transverseSpeed _ (deriv w u) = Real.exp t * transverseSpeed _ (deriv z u)
      rw [← hP', ← hR', transverseSpeed_of_sq, transverseSpeed_of_sq]
      exact hS.1
    · change transverseSpeed (-_) (deriv w u) = Real.exp (-t) * transverseSpeed (-_) (deriv z u)
      have hP₁ : (Complex.I * deriv P (z u)) ^ 2 = -q x (chartAt ℂ x x) := by
        rw [mul_pow, Complex.I_sq, hP', neg_one_mul]
      have hR₁ : (Complex.I * deriv (fun z => c * R z) (w u)) ^ 2 =
          -((Real.exp (-(2 * t)) : ℂ) * r y (chartAt ℂ y y)) := by
        rw [mul_pow, Complex.I_sq, hR', neg_one_mul]
      rw [← hP₁, ← hR₁, transverseSpeed_of_sq, transverseSpeed_of_sq, mul_assoc, mul_assoc,
        Complex.I_mul_re, Complex.I_mul_re, abs_neg, abs_neg]
      exact hS.2
  · have hq0 : q x (chartAt ℂ x x) = 0 := not_not.1 hQ
    obtain ⟨m, hm⟩ := exists_finite_quadDiff_order h.initial h.initial_ne x
    have hm₀ : m ≠ 0 := fun hm₀ =>
      (quadDiff_coeff_ne_zero_iff_order_eq_zero h.initial hm).2 hm₀ hq0
    have hR : r y (chartAt ℂ y y) = 0 :=
      not_not.1 (mt (quadDiff_coeff_ne_zero_iff_order_eq_zero h.terminal (h.zero x m hm)).1 hm₀)
    have hZ (d : ℂ) : transverseSpeed 0 d = 0 := by simpa using transverseSpeed_of_sq 0 d
    change transverseSpeed ((Real.exp (-(2 * t)) : ℂ) * r y (chartAt ℂ y y)) (deriv w u) =
        Real.exp t * transverseSpeed (q x (chartAt ℂ x x)) (deriv z u) ∧
      transverseSpeed (-((Real.exp (-(2 * t)) : ℂ) * r y (chartAt ℂ y y))) (deriv w u) =
        Real.exp (-t) * transverseSpeed (-q x (chartAt ℂ x x)) (deriv z u)
    rw [hq0, hR]
    simp [hZ]

end Thurston