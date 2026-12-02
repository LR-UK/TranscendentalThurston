module

public import Thurston.Levy.CapLocalOrder
public import Mathlib.Topology.Homotopy.Basic

@[expose] public section

/-! # The meromorphic order plus two is the winding of the tangent evaluation -/

open Set Filter Topology Metric Complex
open scoped unitInterval

noncomputable section

namespace Thurston

/-- On a sufficiently small positively oriented cap circle, evaluation on its
tangent twice is homotopic in the nonzero plane to a nonzero constant times
the power loop of degree `m + 2`. -/
theorem exists_capTurning_homotopy_for_all_small_radii {q : ℂ → ℂ} (hq : MeromorphicAt q 0) {m : ℤ}
    (hm : meromorphicOrderAt q 0 = (m : WithTop ℤ)) :
    ∃ (R : ℝ), 0 < R ∧ ∀ r ∈ Ioo 0 R, ∃ (c : ℂ), c ≠ 0 ∧
      ∃ α β : C(Circle, {z : ℂ // z ≠ 0}), α.Homotopic β ∧
        (∀ z : Circle, (α z : ℂ) = q ((r : ℂ) * (z : ℂ)) * (Complex.I * ((r : ℂ) * (z : ℂ))) ^ 2) ∧
        ∀ z : Circle, (β z : ℂ) = c * (z : ℂ) ^ (m + 2) := by
  obtain ⟨g, hg, hg0, he⟩ := (meromorphicOrderAt_eq_int_iff hq).1 hm
  rw [eventually_nhdsWithin_iff] at he
  have hn : ∀ᶠ w in 𝓝 (0 : ℂ), g w ≠ 0 :=
    hg.continuousAt.eventually (isOpen_ne.mem_nhds hg0)
  have hG : ∀ᶠ w in 𝓝 (0 : ℂ), ContinuousAt g w :=
    hg.eventually_analyticAt.mono fun _ h => h.continuousAt
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.1 ((hn.and hG).and he)
  refine ⟨R, hR, fun r hr => ?_⟩
  obtain ⟨hr, hrR⟩ := hr
  let w (z : Circle) := (r : ℂ) * z
  have hwNorm (z : Circle) : ‖w z‖ = r := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hw (z : Circle) : w z ≠ 0 := norm_pos_iff.1 ((hwNorm z).symm ▸ hr)
  let u (p : I × Circle) := ((1 - (p.1 : ℝ) : ℝ) : ℂ) * w p.2
  have hu (p : I × Circle) : u p ∈ ball 0 R := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.2 p.1.2.2), hwNorm]
    exact lt_of_le_of_lt (mul_le_of_le_one_left hr.le (by linarith [p.1.2.1])) hrR
  have hwb (z : Circle) : w z ∈ ball 0 R := by
    rw [mem_ball_zero_iff, hwNorm]
    exact hrR
  let K (p : I × Circle) := w p.2 ^ m * g (u p) * (Complex.I * w p.2) ^ 2
  have hKne (p : I × Circle) : K p ≠ 0 :=
    mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (hw p.2)) (hball (hu p)).1.1)
      (pow_ne_zero _ (mul_ne_zero I_ne_zero (hw p.2)))
  have hKc : Continuous K := by
    have hwc : Continuous w := by dsimp [w]; fun_prop
    have huc : Continuous u := by dsimp [u]; fun_prop
    have hgc : Continuous (g ∘ u) := continuous_iff_continuousAt.2 fun p =>
      ((hball (hu p)).1.2).comp huc.continuousAt
    dsimp [K]
    exact (((hwc.comp continuous_snd).zpow₀ m (fun p => Or.inl (hw p.2))).mul hgc).mul
      ((continuous_const.mul (hwc.comp continuous_snd)).pow 2)
  let H : C(I × Circle, {z : ℂ // z ≠ 0}) := ⟨_, hKc.subtype_mk hKne⟩
  let α : C(Circle, {z : ℂ // z ≠ 0}) := H.comp ⟨fun z => (0, z), by fun_prop⟩
  let β : C(Circle, {z : ℂ // z ≠ 0}) := H.comp ⟨fun z => (1, z), by fun_prop⟩
  let c : ℂ := -(r : ℂ) ^ (m + 2) * g 0
  have hc : c ≠ 0 := mul_ne_zero (neg_ne_zero.2 (zpow_ne_zero _ (by exact_mod_cast hr.ne'))) hg0
  refine ⟨c, hc, α, β, ⟨⟨H, fun _ => rfl, fun _ => rfl⟩⟩, ?_, ?_⟩
  · intro z
    have he' := (hball (hwb z)).2 (hw z)
    rw [sub_zero, smul_eq_mul] at he'
    change w z ^ m * g (u (0, z)) * (Complex.I * w z) ^ 2 = _
    rw [show u (0, z) = w z by simp [u], ← he']
  · intro z
    change w z ^ m * g (u (1, z)) * (Complex.I * w z) ^ 2 = _
    rw [show u (1, z) = 0 by simp [u], mul_pow, I_sq]
    have hh : w z ^ (m + 2) = (r : ℂ) ^ (m + 2) * (z : ℂ) ^ (m + 2) := by
      dsimp only [w]
      exact mul_zpow _ _ _
    have hp : w z ^ (m + 2) = w z ^ m * w z ^ (2 : ℕ) := by
      rw [zpow_add₀ (hw z), zpow_ofNat]
    calc _ = -(w z ^ m * w z ^ (2 : ℕ)) * g 0 := by ring
      _ = c * (z : ℂ) ^ (m + 2) := by rw [← hp, hh]; dsimp only [c]; ring

/-- Choosing one small cap circle gives its winding representative. -/
theorem exists_capTurning_homotopy {q : ℂ → ℂ} (hq : MeromorphicAt q 0) {m : ℤ}
    (hm : meromorphicOrderAt q 0 = (m : WithTop ℤ)) :
    ∃ (r : ℝ), 0 < r ∧ ∃ (c : ℂ), c ≠ 0 ∧
      ∃ α β : C(Circle, {z : ℂ // z ≠ 0}), α.Homotopic β ∧
        (∀ z : Circle, (α z : ℂ) = q ((r : ℂ) * (z : ℂ)) * (Complex.I * ((r : ℂ) * (z : ℂ))) ^ 2) ∧
        ∀ z : Circle, (β z : ℂ) = c * (z : ℂ) ^ (m + 2) := by
  obtain ⟨R, hR, h⟩ := exists_capTurning_homotopy_for_all_small_radii hq hm
  exact ⟨R / 2, half_pos hR, h (R / 2) ⟨half_pos hR, half_lt_self hR⟩⟩

end Thurston
