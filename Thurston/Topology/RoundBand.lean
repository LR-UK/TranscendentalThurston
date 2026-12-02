module

public import Thurston.Modulus.CurveModulus
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Analysis.Convex.PathConnected

@[expose] public section

/-! # Closed round bands and their boundary circles -/

open Set Metric Topology LiZhongQC

namespace Thurston

/-- Every point on a circle of positive radius is a positive real
multiple of a unit complex number. -/
theorem sphere_zero_eq_range_mul_circle {r : ℝ} (hr : 0 < r) :
    sphere (0 : ℂ) r = range (fun z : Circle => (r : ℂ) * (z : ℂ)) := by
  ext w
  constructor
  · intro hw
    have hw' := mem_sphere_zero_iff_norm.mp hw
    have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    let z : Circle := ⟨w / (r : ℂ), mem_sphere_zero_iff_norm.mpr (by
      rw [norm_div, hw', Complex.norm_real, Real.norm_of_nonneg hr.le, div_self hr.ne'])⟩
    exact ⟨z, by change _ * (w / _) = w; field_simp⟩
  · rintro ⟨z, rfl⟩
    simp [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]

/-- The radial parametrisation of the open band. -/
theorem annulus_eq_polar_image {r R : ℝ} (hr : 0 < r) :
    annulus r R = (fun p : ℝ × Circle => (p.1 : ℂ) * (p.2 : ℂ)) ''
      (Ioo r R ×ˢ (univ : Set Circle)) := by
  ext z
  constructor
  · intro hz
    obtain ⟨u, hu⟩ := (sphere_zero_eq_range_mul_circle (hr.trans hz.1)) ▸
      (mem_sphere_zero_iff_norm.mpr rfl : z ∈ sphere (0 : ℂ) ‖z‖)
    exact ⟨(‖z‖, u), ⟨hz, trivial⟩, hu⟩
  · rintro ⟨⟨s, u⟩, ⟨hs, -⟩, rfl⟩
    simpa [annulus, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr.trans hs.1).le] using hs

/-- A round annulus with positive inner radius is path connected. -/
theorem isPathConnected_round_annulus {r R : ℝ} (hr : 0 < r) (h : r < R) :
    IsPathConnected (annulus r R) := by
  rw [annulus_eq_polar_image hr]
  exact (((convex_Ioo r R).isPathConnected (nonempty_Ioo.mpr h)).prod isPathConnected_univ).image
    (by fun_prop)

/-- The closure of the open annulus is the closed radial band. -/
theorem closure_round_annulus {r R : ℝ} (hr : 0 < r) (h : r < R) :
    closure (annulus r R) = {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ R} := by
  let f (p : ℝ × Circle) := (p.1 : ℂ) * (p.2 : ℂ)
  have hf : Continuous f := by fun_prop
  refine subset_antisymm
    (closure_minimal (fun _ hz => ⟨hz.1.le, hz.2.le⟩)
      (isClosed_Icc.preimage continuous_norm)) ?_
  intro z hz
  obtain ⟨u, hu⟩ := (sphere_zero_eq_range_mul_circle (hr.trans_le hz.1)) ▸
    (mem_sphere_zero_iff_norm.mpr rfl : z ∈ sphere (0 : ℂ) ‖z‖)
  rw [annulus_eq_polar_image hr, ← hu]
  apply image_closure_subset_closure_image hf
  refine ⟨(‖z‖, u), ?_, rfl⟩
  rw [closure_prod_eq, closure_Ioo h.ne, closure_univ]
  exact ⟨hz, trivial⟩

end Thurston

