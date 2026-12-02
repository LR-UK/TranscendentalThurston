module

public import Thurston.Topology.AnnulusWinding
public import TauCeti.Analysis.Complex.PlaneSeparation.Basic
public import TauCeti.Analysis.Complex.ContinuousLog.Basic

@[expose] public section

/-! # Jordan curves wind once around their inside

Let `c` be a loop in `ℂ ∖ {0}` with a continuous logarithm along the line,
`c(e^{2πis}) = exp (L s)`, where `L(s+1) = L(s) + 2πi m`.

* `zero_mem_filledHull_of_log_lift`: if `m ≠ 0`, then `0` lies in the filled hull of the image.
  A continuous logarithm on the image would give a periodic logarithm along the line.
* `winding_eq_one_or_neg_one`: if moreover `c` is injective, then `m = ±1`. Otherwise the `m`-th
  root loop `exp (L/m)` is an injective loop around `0` that the rotation by `e^{2πi/m}` moves off
  itself, which is impossible (`false_of_rotation_disjoint`).
-/

open Set Metric Complex Topology Filter TauCeti

noncomputable section

namespace Thurston

/-- **A loop whose logarithm winds surrounds `0`.** -/
theorem zero_mem_filledHull_of_log_lift (c : C(Circle, ℂ)) {L : ℝ → ℂ} (hL : Continuous L)
    (hcL : ∀ s : ℝ, c (Circle.exp (2 * Real.pi * s)) = exp (L s)) {m : ℤ}
    (hper : ∀ s, L (s + 1) = L s + 2 * Real.pi * I * m) (hm : m ≠ 0) :
    (0 : ℂ) ∈ filledHull (range c) := by
  by_contra h0
  have hK : IsCompact (range c) := isCompact_range c.continuous
  have hlog :=
    (hasContinuousLogOn_sub_iff_notMem_filledHull (a := 0) hK.isClosed hK.isBounded).2 h0
  obtain ⟨Lc, hLcc, hLce⟩ := hasContinuousLogOn_iff.1 hlog
  have he : Continuous fun s : ℝ => Circle.exp (2 * Real.pi * s) := by fun_prop
  let u : ℝ → ℂ := fun s => Lc (c (Circle.exp (2 * Real.pi * s)))
  have hu : Continuous u := hLcc.comp_continuous (c.continuous.comp he) fun s => mem_range_self _
  have huL : ∀ s, exp (u s) = exp (L s) := fun s => by
    have := hLce _ (mem_range_self (Circle.exp (2 * Real.pi * s)))
    simp only [sub_zero] at this
    show exp (Lc _) = _
    rw [this, hcL]
  obtain ⟨n, hn⟩ := exists_int_forall_eq_add_of_exp_eq hu hL huL
  have hup : u 1 = u 0 := by
    show Lc (c (Circle.exp (2 * Real.pi * 1))) = Lc (c (Circle.exp (2 * Real.pi * 0)))
    rw [mul_one, mul_zero, Circle.exp_two_pi, Circle.exp_zero]
  have h1 := hper 0
  rw [zero_add, hn 1, hn 0, hup] at h1
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have : (2 * Real.pi * I : ℂ) * m = 0 := by linear_combination -h1
  rcases mul_eq_zero.1 this with h | h
  · exact hpi h
  · exact hm (by exact_mod_cast h)

/-- **A Jordan loop winds once around its inside.** -/
theorem winding_eq_one_or_neg_one (c : C(Circle, ℂ)) (hc : Function.Injective c) {L : ℝ → ℂ}
    (hL : Continuous L) (hcL : ∀ s : ℝ, c (Circle.exp (2 * Real.pi * s)) = exp (L s)) {m : ℤ}
    (hper : ∀ s, L (s + 1) = L s + 2 * Real.pi * I * m) (hm : m ≠ 0) : m = 1 ∨ m = -1 := by
  by_contra hm1
  push Not at hm1
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  -- the `m`-th root loop
  set R : ℝ → ℂ := fun s => L s / m with hR
  have hRc : Continuous R := hL.div_const _
  have hRper : ∀ s, R (s + 1) = R s + 2 * Real.pi * I * (1 : ℤ) := fun s => by
    simp only [hR, hper]; push_cast; field_simp
  have hP : Function.Periodic (fun s => exp (R s)) 1 := fun s => by
    show exp (R (s + 1)) = exp (R s)
    rw [hRper, exp_add]
    have : exp (2 * Real.pi * I * ((1 : ℤ) : ℂ)) = 1 := by
      rw [show (2 * Real.pi * I * ((1 : ℤ) : ℂ)) = ((1 : ℤ) : ℂ) * (2 * Real.pi * I) by ring]
      exact exp_int_mul_two_pi_mul_I 1
    rw [this, mul_one]
  have hq : Topology.IsQuotientMap Circle.exp :=
    Circle.isCoveringMap_exp.isQuotientMap (fun c => ⟨_, Circle.exp_arg c⟩)
  let g : C(ℝ, ℂ) := ⟨fun θ => exp (R (θ / (2 * Real.pi))), by fun_prop⟩
  have hfac : Function.FactorsThrough g Circle.exp := fun a b hab => by
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 hab
    show exp (R (a / (2 * Real.pi))) = exp (R (b / (2 * Real.pi)))
    have : a / (2 * Real.pi) = b / (2 * Real.pi) + n := by rw [hn]; field_simp
    rw [this]; simpa using hP.int_mul n (b / (2 * Real.pi))
  let r := hq.lift g hfac
  have hr : ∀ s : ℝ, r (Circle.exp (2 * Real.pi * s)) = exp (R s) := fun s => by
    have := DFunLike.congr_fun (hq.lift_comp g hfac) (2 * Real.pi * s)
    rw [ContinuousMap.comp_apply] at this
    rw [this]
    show exp (R (2 * Real.pi * s / (2 * Real.pi))) = _
    rw [mul_div_cancel_left₀ _ (by positivity)]
  have hcover : ∀ θ : Circle, ∃ s : ℝ, Circle.exp (2 * Real.pi * s) = θ := fun θ =>
    ⟨Complex.arg θ / (2 * Real.pi), by
      rw [mul_div_cancel₀ _ (by positivity)]; exact Circle.exp_arg θ⟩
  have hpow : ∀ s : ℝ, (r (Circle.exp (2 * Real.pi * s))) ^ m = c (Circle.exp (2 * Real.pi * s)) :=
    fun s => by
      rw [hr, hcL, ← exp_int_mul]
      congr 1; simp only [hR]; field_simp
  -- `r` is injective
  have hrinj : Function.Injective r := fun θ θ' h => by
    obtain ⟨s, rfl⟩ := hcover θ
    obtain ⟨s', rfl⟩ := hcover θ'
    apply hc
    rw [← hpow, ← hpow, h]
  -- the rotation
  set ω : ℂ := exp (2 * Real.pi * I / m) with hω
  have hωn : ‖ω‖ = 1 := by
    rw [hω, norm_exp]
    have : (2 * Real.pi * I / m : ℂ).re = 0 := by
      rw [show (2 * Real.pi * I / m : ℂ) = ((2 * Real.pi / m : ℝ) : ℂ) * I by push_cast; ring,
        re_ofReal_mul, I_re, mul_zero]
    rw [this, Real.exp_zero]
  have hωm : ω ^ m = 1 := by
    rw [hω, ← exp_int_mul, show ((m : ℂ) * (2 * Real.pi * I / m)) = 2 * Real.pi * I by
      field_simp]
    exact exp_two_pi_mul_I
  have hω1 : ω ≠ 1 := by
    intro h
    rw [hω, exp_eq_one_iff] at h
    obtain ⟨n, hn⟩ := h
    have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    have : (1 : ℂ) = n * m := by
      have := hn; field_simp at this; linear_combination this
    have hz : (1 : ℤ) = n * m := by exact_mod_cast this
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hz.symm with ⟨-, h⟩ | ⟨-, h⟩
    · exact hm1.1 h
    · exact hm1.2 h
  have hdisj : Disjoint (range r) ((fun w => ω * w) '' range r) := by
    rw [disjoint_left]
    rintro _ ⟨θ', rfl⟩ ⟨_, ⟨θ, rfl⟩, heq⟩
    obtain ⟨s, rfl⟩ := hcover θ
    obtain ⟨s', rfl⟩ := hcover θ'
    simp only at heq
    have hcc : c (Circle.exp (2 * Real.pi * s)) = c (Circle.exp (2 * Real.pi * s')) := by
      rw [← hpow, ← hpow, ← heq, mul_zpow, hωm, one_mul]
    have := hc hcc
    rw [this] at heq
    have hr0 : r (Circle.exp (2 * Real.pi * s')) ≠ 0 := by rw [hr]; exact exp_ne_zero _
    exact hω1 (mul_eq_right₀ hr0 |>.1 heq)
  exact false_of_rotation_disjoint (isJordanCurve_range r.continuous hrinj)
    (zero_mem_filledHull_of_log_lift r hRc hr hRper one_ne_zero) hωn hdisj

end Thurston
