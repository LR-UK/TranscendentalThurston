module

public import Thurston.Levy.MeromorphicCoordinateWinding
public import Thurston.Levy.ReciprocalCapWinding

@[expose] public section

/-! # Tangent evaluation on a reciprocal overlap -/

open Set Filter Function Metric Topology
open scoped Topology

noncomputable section

namespace Thurston

theorem tendsto_reciprocal_coordinate_nhdsNE {a z : ℂ} (ha : a ≠ 0) (hz : z ≠ 0) :
    Tendsto (fun y : ℂ => a / y) (𝓝[≠] z) (𝓝[≠] (a / z)) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · exact (continuousAt_const.div continuousAt_id hz).continuousWithinAt
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds hz)] with y hy hy₀
    intro h
    apply hy
    change a / y = a / z at h
    have h' := (div_eq_div_iff hy₀ hz).1 h
    exact (mul_left_cancel₀ ha h').symm

/-- On a reciprocal collar the normalized reference coefficient and the
normalized scalar quotient multiply to the original tangent value.
The coordinates transform by the inverse circle parameter. -/
theorem reciprocal_cap_tangent_value_eq_mul
    {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (t : Circle)
    {q p f : ℂ → ℂ} 
    {F P : ℂ} 
    (hF : Tendsto f (𝓝[≠] ((r : ℂ) * (t : ℂ))) (𝓝 F))
    (hP : Tendsto p (𝓝[≠] (((a / r : ℝ) : ℂ) * ((t⁻¹ : Circle) : ℂ))) (𝓝 P))
    (hq : ContinuousAt q ((r : ℂ) * (t : ℂ)))
    (hEq : ∀ᶠ w in 𝓝[≠] ((r : ℂ) * (t : ℂ)),
      q w = f w * p ((a : ℂ) / w) * ((-(a : ℂ)) / w ^ 2) ^ 2) :
    let z := (r : ℂ) * (t : ℂ)
    let w := ((a / r : ℝ) : ℂ) * ((t⁻¹ : Circle) : ℂ)
    q z * (Complex.I * z) ^ 2 = F * (P * (Complex.I * w) ^ 2) := by
  dsimp
  let z := (r : ℂ) * (t : ℂ)
  let w := ((a / r : ℝ) : ℂ) * ((t⁻¹ : Circle) : ℂ)
  let τ (y : ℂ) := (a : ℂ) / y
  have hA := Complex.ofReal_ne_zero.2 ha.ne'
  have hR := Complex.ofReal_ne_zero.2 hr.ne'
  have hZ : z ≠ 0 := mul_ne_zero hR (Circle.coe_ne_zero t)
  have hw : τ z = w := by
    dsimp [τ, z, w]
    rw [Complex.ofReal_div]
    field_simp [hR, Circle.coe_ne_zero t]
  have hτ : Tendsto τ (𝓝[≠] z) (𝓝[≠] w) :=
    hw ▸ tendsto_reciprocal_coordinate_nhdsNE hA hZ
  have hDer : ContinuousAt (fun y : ℂ => (-(a : ℂ)) / y ^ 2) z :=
    continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero _ hZ)
  have hT : Tendsto q (𝓝[≠] z) (𝓝 (F * P * (-(a : ℂ) / z ^ 2) ^ 2)) :=
    ((hF.mul (hP.comp hτ)).mul
      ((hDer.pow 2).tendsto.mono_left nhdsWithin_le_nhds)).congr' (hEq.mono fun _ h => h.symm)
  have hVal := tendsto_nhds_unique (hq.tendsto.mono_left nhdsWithin_le_nhds) hT
  have hTan : (-(a : ℂ) / z ^ 2) * (Complex.I * z) = -(Complex.I * w) := by
    rw [← hw]
    dsimp [τ]
    field_simp [hZ]
  change q z * (Complex.I * z) ^ 2 = F * (P * (Complex.I * w) ^ 2)
  rw [hVal, mul_assoc, mul_assoc, ← mul_pow, hTan, neg_sq]

end Thurston
