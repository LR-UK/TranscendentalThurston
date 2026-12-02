module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.Uniform
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section

/-! # Moving an interior point while keeping the exterior of a disc fixed -/

open Set Function Metric Topology
open scoped NNReal

namespace Thurston

/-- An interior point of the unit disc can be moved to its centre by
an ambient homeomorphism that fixes the bounding circle and the exterior. -/
theorem exists_homeomorph_zero_eq_of_norm_lt_one {a : ℂ} (ha : ‖a‖ < 1) :
    ∃ H : ℂ ≃ₜ ℂ, H 0 = a ∧ ∀ z, 1 ≤ ‖z‖ → H z = z := by
  let u (z : ℂ) : ℝ := max 0 (1 - ‖z‖)
  have hu : LipschitzWith 1 u := by
    apply LipschitzWith.const_max _ 0
    exact (lipschitzWith_iff_dist_le_mul.2 fun x y : ℂ => by
      have he : (1 - ‖x‖) - (1 - ‖y‖) = ‖y‖ - ‖x‖ := by ring
      rw [Real.dist_eq, he, dist_eq_norm, NNReal.coe_one, one_mul, abs_sub_comm ‖y‖ ‖x‖]
      exact abs_norm_sub_norm_le x y)
  let v (z : ℂ) := u z • a
  have hv : LipschitzWith ‖a‖₊ v := lipschitzWith_iff_dist_le_mul.2 fun x y => by
    rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
    have h := hu.dist_le_mul x y
    rw [Real.dist_eq] at h
    simpa [mul_comm ‖a‖] using mul_le_mul_of_nonneg_right h (norm_nonneg a)
  let f (z : ℂ) := z + v z
  have hf : Continuous f := continuous_id.add hv.continuous
  have hconst : (‖a‖₊ : ℝ≥0) < 1 := by exact_mod_cast ha
  have hsurj : Surjective f := by
    intro y
    let g (z : ℂ) := y - v z
    have hg : ContractingWith ‖a‖₊ g := ⟨hconst, lipschitzWith_iff_dist_le_mul.2 fun x z => by
      change dist (y - v x) (y - v z) ≤ ‖a‖ * dist x z
      rw [dist_sub_left]
      exact hv.dist_le_mul x z⟩
    let z := ContractingWith.fixedPoint g hg
    have hz : y - v z = z := hg.fixedPoint_isFixedPt
    exact ⟨z, (sub_eq_iff_eq_add.1 hz).symm⟩
  have hanti : AntilipschitzWith ⟨(1 - ‖a‖)⁻¹, inv_nonneg.2 (sub_nonneg.2 ha.le)⟩ f :=
    AntilipschitzWith.of_le_mul_dist fun x y => by
      have h := dist_triangle (f x - v x) (f y - v x) (f y - v y)
      have hx : f x - v x = x := add_sub_cancel_right x _
      have hy : f y - v y = y := add_sub_cancel_right y _
      rw [hx, hy] at h
      have h₁ : dist x (f y - v x) = dist (f x) (f y) := by
        calc
          _ = dist (f x - v x) (f y - v x) := congrArg (fun u => dist u (f y - v x)) hx.symm
          _ = _ := dist_sub_right _ _ _
      have h₂ : dist (f y - v x) y = dist (v x) (v y) := by
        calc
          _ = dist (f y - v x) (f y - v y) := congrArg (dist (f y - v x)) hy.symm
          _ = _ := dist_sub_left _ _ _
      rw [h₁, h₂] at h
      have hh := hv.dist_le_mul x y
      change dist (v x) (v y) ≤ ‖a‖ * dist x y at hh
      change dist x y ≤ (1 - ‖a‖)⁻¹ * dist (f x) (f y)
      rw [← div_eq_inv_mul]
      apply (le_div_iff₀ (sub_pos.2 ha)).2
      linarith
  let H := (hanti.isEmbedding hf).toHomeomorphOfSurjective hsurj
  refine ⟨H, ?_, fun z hz => ?_⟩
  · change f 0 = a
    simp [f, v, u]
  · change f z = z
    simp [f, v, u, max_eq_left (sub_nonpos.2 hz)]

end Thurston
