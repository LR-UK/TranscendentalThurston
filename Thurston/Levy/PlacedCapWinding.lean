module

public import Thurston.Levy.CapWindingDegree
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

@[expose] public section

/-! # Winding on actual circles from uniform convergence on the cap collar -/

open Set Filter Metric Topology Complex
noncomputable section
namespace Thurston

/-- A nonvanishing limiting cap circle keeps its exact winding in
the corresponding conformal circle on every sufficiently late
surface. Local coefficient convergence on the collar is enough. -/
theorem eventually_cap_winding_of_locallyUniform_coefficients
    {U : Set ℂ} (hU : IsOpen U) {r : ℝ} (hr : 0 < r)
    {q : ℂ → ℂ} (F : ℕ → ℂ → ℂ)
    (hF : ∀ n, ContinuousOn (F n) U)
    (hconv : TendstoLocallyUniformlyOn F q atTop U)
    (hCircle : MapsTo (fun z : Circle => (r : ℂ) * (z : ℂ)) univ U)
    (α : C(Circle, {z : ℂ // z ≠ 0}))
    (hα : ∀ z : Circle, (α z : ℂ) = q ((r : ℂ) * (z : ℂ)) *
      (Complex.I * ((r : ℂ) * (z : ℂ))) ^ 2) :
    ∀ᶠ n in atTop, ∃ αn : C(Circle, {z : ℂ // z ≠ 0}),
      nonzeroLoopDegree αn = nonzeroLoopDegree α ∧
      ∀ z : Circle, (αn z : ℂ) = F n ((r : ℂ) * (z : ℂ)) *
        (Complex.I * ((r : ℂ) * (z : ℂ))) ^ 2 := by
  let c (z : Circle) : ℂ := (r : ℂ) * (z : ℂ)
  let w (z : Circle) : ℂ := (Complex.I * c z) ^ 2
  have hc : Continuous c := by dsimp [c]; fun_prop
  have hw : Continuous w := by dsimp [w]; fun_prop
  let G (n : ℕ) : C(Circle, ℂ) := ⟨fun z => F n (c z) * w z,
    (continuousOn_univ.mp ((hF n).comp hc.continuousOn hCircle)).mul hw⟩
  have hRange : range c ⊆ U := by
    rintro _ ⟨z, hz⟩
    exact hz ▸ hCircle (mem_univ z)
  have hconv' := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).1 hconv (range c)
    hRange (isCompact_range hc)
  have hGW : TendstoUniformly (fun n => G n) (fun z => (α z : ℂ)) atTop := by
    apply Metric.tendstoUniformly_iff.2
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hconv' (ε / r ^ 2) (div_pos hε (sq_pos_of_pos hr))]
      with n hn z
    have h := hn (c z) (mem_range_self z)
    have hNorm : ‖w z‖ = r ^ 2 := by
      simp [w, c, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le, Circle.norm_coe]
    rw [dist_eq_norm] at h ⊢
    change ‖(α z : ℂ) - F n (c z) * w z‖ < ε
    rw [show (α z : ℂ) = q (c z) * w z from hα z, ← sub_mul, norm_mul, hNorm]
    exact (lt_div_iff₀ (sq_pos_of_pos hr)).1 h
  exact eventually_nonzeroLoopDegree_eq_of_tendstoUniformly α G hGW

end Thurston