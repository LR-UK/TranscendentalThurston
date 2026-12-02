module

public import Thurston.Cylinder.CylinderWeight

@[expose] public section

/-! # Intersection of cylinder cores and essential descendants -/

open Filter Topology
open scoped ENNReal NNReal Manifold ContDiff

namespace Thurston

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S}

/-- The intersection estimate follows from the norm test at the second curve and the
norm-modulus identity for the first curve. -/
theorem SimpleClass.int_sq_mul_mod_mul_mod_le_one (m : MarkedStructure S)
    (α β : SimpleClass A)
    (hdual : normSq m (weightedCurve A 1 α) * α.mod m = 1) :
    (α.int β : ℝ≥0∞) ^ 2 * α.mod m * β.mod m ≤ 1 := by
  have h := le_normSq m (weightedCurve A 1 α) β
  simp only [weightedCurve, ENNReal.coe_one, one_mul] at h
  calc
    (α.int β : ℝ≥0∞) ^ 2 * α.mod m * β.mod m =
        ((α.int β : ℝ≥0∞) ^ 2 * β.mod m) * α.mod m := by ac_rfl
    _ ≤ normSq m (weightedCurve A 1 α) * α.mod m := mul_le_mul' h le_rfl
    _ = 1 := hdual

/-- A core and an essential descendant with positive lower bounds for their
normalised moduli at the same depth have zero geometric intersection. -/
theorem SimpleClass.int_eq_zero_of_ray_mod_bounds
    (M : ℝ → MarkedStructure S) (α β : SimpleClass A)
    (hdual : ∀ᶠ t in atTop, normSq (M t) (weightedCurve A 1 α) * α.mod (M t) = 1)
    {a b : ℝ≥0∞} (ha : a ≠ 0) (hb : b ≠ 0)
    (hα : ∀ᶠ t in atTop, a ≤ ENNReal.ofReal (Real.exp (-(2 * t))) * α.mod (M t))
    (hβ : ∀ᶠ t in atTop, b ≤ ENNReal.ofReal (Real.exp (-(2 * t))) * β.mod (M t)) :
    α.int β = 0 := by
  by_contra h
  have hi : (1 : ℝ≥0∞) ≤ (α.int β : ℝ≥0∞) := by
    exact_mod_cast (Order.one_le_iff_ne_zero.2 h : (1 : ℕ∞) ≤ α.int β)
  have hmod : ∀ᶠ t in atTop, α.mod (M t) * β.mod (M t) ≤ 1 := by
    filter_upwards [hdual] with t ht
    have hi' : (1 : ℝ≥0∞) ≤ (α.int β : ℝ≥0∞) ^ 2 := by
      simpa using (pow_le_pow_left' hi 2)
    calc
      α.mod (M t) * β.mod (M t) ≤ (α.int β : ℝ≥0∞) ^ 2 * α.mod (M t) * β.mod (M t) := by
        simpa only [one_mul] using mul_le_mul' (mul_le_mul' hi' (le_refl (α.mod (M t)))) (le_refl (β.mod (M t)))
      _ ≤ 1 := α.int_sq_mul_mod_mul_mod_le_one (M t) β ht
  have he : ∀ᶠ t : ℝ in atTop, a * b ≤ ENNReal.ofReal (Real.exp (-(4 * t))) := by
    filter_upwards [hα, hβ, hmod] with t hta htb htm
    let e := ENNReal.ofReal (Real.exp (-(2 * t)))
    calc
      a * b ≤ (e * α.mod (M t)) * (e * β.mod (M t)) := mul_le_mul' hta htb
      _ = (e * e) * (α.mod (M t) * β.mod (M t)) := by ac_rfl
      _ ≤ e * e := by simpa using (mul_le_mul' (le_refl (e * e)) htm)
      _ = ENNReal.ofReal (Real.exp (-(4 * t))) := by
        dsimp [e]
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2
        ring
  have ht : Tendsto (fun t : ℝ => ENNReal.ofReal (Real.exp (-(4 * t)))) atTop (𝓝 0) := by
    have hneg : Tendsto (fun t : ℝ => -(4 * t)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp ((tendsto_const_mul_atTop_of_pos (show (0 : ℝ) < 4 by norm_num)).2 tendsto_id)
    simpa [Function.comp_def] using
      (ENNReal.continuous_ofReal.continuousAt (x := 0)).tendsto.comp (Real.tendsto_exp_atBot.comp hneg)
  exact (mul_ne_zero ha hb) (nonpos_iff_eq_zero.1 (le_of_tendsto_of_tendsto tendsto_const_nhds ht he))

end Thurston

