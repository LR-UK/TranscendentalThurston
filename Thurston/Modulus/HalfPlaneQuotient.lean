module

public import Thurston.Modulus.CurveModulus
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

@[expose] public section

/-! # The quotient of the upper half-plane by a dilation is a round annulus (band plan, step 5)

Let `ℓ > 0` and `λ = e^ℓ`. The map `hqMap ℓ z = exp(2πi log z / ℓ)` sends `ℍ` onto the round
annulus `R = {e^{-2π²/ℓ} < |w| < 1}`, and its fibres are exactly the orbits of `z ↦ λz`
(`hqMap_eq_iff`).

**Theorem** (`exists_confAnnulus_of_dilation_quotient`). Let `q : ℂ → Y` be holomorphic on `ℍ`,
invariant under `z ↦ λz`, and injective modulo this dilation. Then `q` descends to an embedded
conformal annulus `e : R → Y` with image `q(ℍ)` and modulus `π/ℓ`.

The descended map is `e = q ∘ branch`, where `branch ℓ θ w = exp(ℓ (log(w e^{-iθ}) + iθ)/(2πi))` is
a local inverse of `hqMap` (`hqMap_branch`). Branches with different `θ` differ by powers of `λ`,
so `e` is holomorphic across the slit.
-/

open Set Complex Filter Topology
open scoped Real Manifold

noncomputable section

namespace Thurston

/-- `z ↦ exp(2πi log z / ℓ)`. -/
def hqMap (ℓ : ℝ) (z : ℂ) : ℂ := exp (2 * π * I * log z / ℓ)

/-- A local inverse of `hqMap`: `w ↦ exp(ℓ (log(w e^{-iθ}) + iθ) / (2πi))`. -/
def branch (ℓ θ : ℝ) (w : ℂ) : ℂ :=
  exp (ℓ * (log (w * exp (-(θ * I))) + θ * I) / (2 * π * I))

/-- The upper half-plane. -/
def upperHalf' : Set ℂ := {z | 0 < z.im}

/-- The round annulus `{e^{-2π²/ℓ} < |w| < 1}`. -/
def dilAnnulus (ℓ : ℝ) : Set ℂ := LiZhongQC.annulus (Real.exp (-(2 * π ^ 2 / ℓ))) 1

variable {ℓ : ℝ}

theorem two_pi_I_ne_zero : (2 * π * I : ℂ) ≠ 0 := by
  simp [Real.pi_ne_zero, I_ne_zero]

theorem arg_pos_lt_pi_of_im_pos {z : ℂ} (hz : 0 < z.im) : 0 < arg z ∧ arg z < π := by
  refine ⟨lt_of_le_of_ne (arg_nonneg_iff.2 hz.le) fun h => ?_, ?_⟩
  · have := (arg_eq_zero_iff.1 h.symm).2; linarith
  · exact lt_of_le_of_ne (arg_le_pi z) fun h => by
      have := (arg_eq_pi_iff.1 h).2; linarith

theorem norm_hqMap (hℓ : 0 < ℓ) (z : ℂ) : ‖hqMap ℓ z‖ = Real.exp (-(2 * π * arg z / ℓ)) := by
  rw [hqMap, norm_exp]
  congr 1
  have : (2 * π * I * log z / ℓ : ℂ) = ((2 * π / ℓ : ℝ) : ℂ) * (I * log z) := by
    push_cast; field_simp
  rw [this, re_ofReal_mul]
  simp [log_im]
  ring

theorem hqMap_mem (hℓ : 0 < ℓ) {z : ℂ} (hz : z ∈ upperHalf') : hqMap ℓ z ∈ dilAnnulus ℓ := by
  obtain ⟨h0, hπ⟩ := arg_pos_lt_pi_of_im_pos hz
  show _ < ‖_‖ ∧ ‖_‖ < 1
  rw [norm_hqMap hℓ]
  constructor
  · apply Real.exp_lt_exp.2
    rw [neg_lt_neg_iff, div_lt_div_iff_of_pos_right hℓ]; nlinarith [Real.pi_pos]
  · rw [show (1 : ℝ) = Real.exp 0 from Real.exp_zero.symm, Real.exp_lt_exp, neg_lt_zero]
    positivity

/-- The fibres of `hqMap` on `ℍ` are the orbits of `z ↦ e^ℓ z`. -/
theorem hqMap_eq_iff (hℓ : 0 < ℓ) {z₁ z₂ : ℂ} (h₁ : z₁ ≠ 0) (h₂ : z₂ ≠ 0)
    (h : hqMap ℓ z₁ = hqMap ℓ z₂) : ∃ k : ℤ, z₁ = exp (k * ℓ) * z₂ := by
  obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 h
  have hℓ' : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ.ne'
  have hlog : log z₁ = log z₂ + k * ℓ := by
    have := congrArg (fun x => x * ℓ / (2 * π * I)) hk
    beta_reduce at this
    field_simp at this
    linear_combination this
  refine ⟨k, ?_⟩
  rw [← exp_log h₁, ← exp_log h₂, hlog, exp_add, mul_comm]

theorem branch_log_im (hℓ : 0 < ℓ) (θ : ℝ) (w : ℂ) :
    (ℓ * (log (w * exp (-(θ * I))) + θ * I) / (2 * π * I)).im =
      -(ℓ * Real.log ‖w‖ / (2 * π)) := by
  have hnorm : ‖w * exp (-(θ * I))‖ = ‖w‖ := by
    rw [norm_mul, norm_exp]; simp
  have e : (ℓ * (log (w * exp (-(θ * I))) + θ * I) / (2 * π * I) : ℂ) =
      -(I * (((ℓ / (2 * π) : ℝ) : ℂ) * (log (w * exp (-(θ * I))) + θ * I))) := by
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    rw [div_eq_iff two_pi_I_ne_zero]; push_cast; field_simp; ring_nf
    linear_combination ((ℓ : ℂ) * θ * I + (ℓ : ℂ) * log (w * exp (-(θ * I)))) * I_sq
  rw [e, neg_im, mul_im, I_re, I_im, zero_mul, one_mul, zero_add, re_ofReal_mul, add_re,
    log_re, hnorm]
  simp; ring

theorem branch_im_mem (hℓ : 0 < ℓ) (θ : ℝ) {w : ℂ} (hw : w ∈ dilAnnulus ℓ) :
    0 < (ℓ * (log (w * exp (-(θ * I))) + θ * I) / (2 * π * I)).im ∧
      (ℓ * (log (w * exp (-(θ * I))) + θ * I) / (2 * π * I)).im < π := by
  rw [branch_log_im hℓ]
  obtain ⟨h1, h2⟩ := hw
  have hw0 : 0 < ‖w‖ := (Real.exp_pos _).trans h1
  have hlog1 : Real.log ‖w‖ < 0 := Real.log_neg hw0 h2
  have hlog2 : -(2 * π ^ 2 / ℓ) < Real.log ‖w‖ := by
    rw [Real.lt_log_iff_exp_lt hw0]; exact h1
  constructor
  · have : 0 < ℓ * -Real.log ‖w‖ := mul_pos hℓ (by linarith)
    have : 0 < ℓ * -Real.log ‖w‖ / (2 * π) := div_pos this (by positivity)
    linarith [show -(ℓ * Real.log ‖w‖ / (2 * π)) = ℓ * -Real.log ‖w‖ / (2 * π) by ring]
  · have h3 : ℓ * -Real.log ‖w‖ < 2 * π ^ 2 := by
      have := (lt_div_iff₀ hℓ).1 (show -Real.log ‖w‖ < 2 * π ^ 2 / ℓ by linarith)
      linarith [mul_comm ℓ (-Real.log ‖w‖)]
    rw [show -(ℓ * Real.log ‖w‖ / (2 * π)) = ℓ * -Real.log ‖w‖ / (2 * π) by ring,
      div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]

theorem branch_mem (hℓ : 0 < ℓ) (θ : ℝ) {w : ℂ} (hw : w ∈ dilAnnulus ℓ) :
    branch ℓ θ w ∈ upperHalf' := by
  obtain ⟨h0, hπ⟩ := branch_im_mem hℓ θ hw
  show 0 < (exp _).im
  rw [exp_im]
  exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi h0 hπ)

theorem hqMap_branch (hℓ : 0 < ℓ) (θ : ℝ) {w : ℂ} (hw : w ∈ dilAnnulus ℓ) :
    hqMap ℓ (branch ℓ θ w) = w := by
  obtain ⟨h0, hπ⟩ := branch_im_mem hℓ θ hw
  have hw0 : w ≠ 0 := by
    intro h; have := hw.1; rw [h, norm_zero] at this; linarith [Real.exp_pos (-(2 * π ^ 2 / ℓ))]
  have hℓ' : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ.ne'
  rw [hqMap, branch, log_exp (by linarith [Real.pi_pos]) hπ.le]
  have : 2 * π * I * (ℓ * (log (w * exp (-(θ * I))) + θ * I) / (2 * π * I)) / ℓ =
      log (w * exp (-(θ * I))) + θ * I := by
    field_simp [two_pi_I_ne_zero]
  rw [this, exp_add, exp_log (mul_ne_zero hw0 (exp_ne_zero _)), mul_assoc, ← exp_add]
  simp

/-- Invariance under all powers of the dilation. -/
theorem dilation_zpow_invariant {Y : Type*} {q : ℂ → Y} (hinv : ∀ z ∈ upperHalf',
    q (exp ℓ * z) = q z) (k : ℤ) {z : ℂ} (hz : z ∈ upperHalf') : q (exp (k * ℓ) * z) = q z := by
  have hmem : ∀ j : ℤ, exp (j * ℓ) * z ∈ upperHalf' := fun j => by
    show 0 < (exp (j * ℓ) * z).im
    rw [show (j * ℓ : ℂ) = ((j * ℓ : ℝ) : ℂ) by push_cast; ring, ← ofReal_exp, im_ofReal_mul]
    exact mul_pos (Real.exp_pos _) hz
  induction k using Int.induction_on with
  | zero => simp
  | succ j ih =>
    rw [← ih, ← hinv _ (hmem j), ← mul_assoc, ← exp_add]; push_cast; ring_nf
  | pred j ih =>
    rw [← ih, ← hinv _ (hmem (-(j : ℤ) - 1)), ← mul_assoc, ← exp_add]; push_cast; ring_nf

theorem hqMap_dilate (hℓ : 0 < ℓ) (k : ℤ) {z : ℂ} (hz : z ≠ 0) :
    hqMap ℓ (exp (k * ℓ) * z) = hqMap ℓ z := by
  have hℓ' : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ.ne'
  have he : exp (k * ℓ) = ((Real.exp (k * ℓ) : ℝ) : ℂ) := by push_cast; ring_nf
  rw [hqMap, hqMap, he, log_ofReal_mul (Real.exp_pos _) hz, Real.log_exp]
  have : 2 * π * I * (((k * ℓ : ℝ) : ℂ) + log z) / ℓ = 2 * π * I * log z / ℓ + k * (2 * π * I) := by
    push_cast; field_simp; ring
  rw [this, exp_add, exp_int_mul_two_pi_mul_I, mul_one]

theorem ne_zero_of_mem_upperHalf' {z : ℂ} (hz : z ∈ upperHalf') : z ≠ 0 := by
  rintro rfl; simp [upperHalf'] at hz

theorem branch_differentiableAt (θ : ℝ) {w : ℂ} (hw : w * exp (-(θ * I)) ∈ slitPlane) :
    DifferentiableAt ℂ (branch ℓ θ) w := by
  unfold branch
  have h1 : DifferentiableAt ℂ (fun w : ℂ => log (w * exp (-(θ * I)))) w :=
    (differentiableAt_id.mul_const _).clog hw
  exact (((h1.add_const _).const_mul _).div_const _).cexp

/-- **The quotient of `ℍ` by a dilation is a round annulus.** -/
theorem exists_confAnnulus_of_dilation_quotient {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace ℂ Y] (hℓ : 0 < ℓ) {q : ℂ → Y}
    (hq : ∀ z ∈ upperHalf', MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) q z)
    (hinv : ∀ z ∈ upperHalf', q (exp ℓ * z) = q z)
    (hfib : ∀ z₁ ∈ upperHalf', ∀ z₂ ∈ upperHalf', q z₁ = q z₂ →
      ∃ k : ℤ, z₁ = exp (k * ℓ) * z₂) :
    ∃ A : ConfAnnulus Y, A.e '' A.dom = q '' upperHalf' ∧
      A.mod = ENNReal.ofReal (π / ℓ) := by
  have hr : 0 < Real.exp (-(2 * π ^ 2 / ℓ)) := Real.exp_pos _
  have hr' : Real.exp (-(2 * π ^ 2 / ℓ)) < 1 := by
    rw [show (1 : ℝ) = Real.exp 0 from Real.exp_zero.symm, Real.exp_lt_exp, neg_lt_zero]
    positivity
  have hw0 : ∀ w ∈ dilAnnulus ℓ, w ≠ 0 := fun w hw h => by
    have := hw.1; rw [h, norm_zero] at this; linarith
  -- independence of the branch
  have hindep : ∀ θ θ' : ℝ, ∀ w ∈ dilAnnulus ℓ, q (branch ℓ θ w) = q (branch ℓ θ' w) := by
    intro θ θ' w hw
    obtain ⟨k, hk⟩ := hqMap_eq_iff hℓ (ne_zero_of_mem_upperHalf' (branch_mem hℓ θ hw))
      (ne_zero_of_mem_upperHalf' (branch_mem hℓ θ' hw))
      ((hqMap_branch hℓ θ hw).trans (hqMap_branch hℓ θ' hw).symm)
    rw [hk]; exact dilation_zpow_invariant hinv k (branch_mem hℓ θ' hw)
  have hopen : IsOpen (dilAnnulus ℓ) := LiZhongQC.isOpen_annulus _ _
  have hinj : InjOn (fun w => q (branch ℓ 0 w)) (dilAnnulus ℓ) := by
    intro w₁ h₁ w₂ h₂ h
    obtain ⟨k, hk⟩ := hfib _ (branch_mem hℓ 0 h₁) _ (branch_mem hℓ 0 h₂) h
    rw [← hqMap_branch hℓ 0 h₁, ← hqMap_branch hℓ 0 h₂, hk,
      hqMap_dilate hℓ k (ne_zero_of_mem_upperHalf' (branch_mem hℓ 0 h₂))]
  have hholo : ∀ w₀ ∈ dilAnnulus ℓ,
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun w => q (branch ℓ 0 w)) w₀ := by
    intro w₀ hw₀
    set θ := arg w₀
    have hslit : w₀ * exp (-(θ * I)) ∈ slitPlane := by
      have : w₀ * exp (-(θ * I)) = (‖w₀‖ : ℂ) := by
        conv_lhs => rw [← norm_mul_exp_arg_mul_I w₀]
        rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
      rw [this, ofReal_mem_slitPlane]; exact norm_pos_iff.2 (hw0 w₀ hw₀)
    have hd := (hq _ (branch_mem hℓ θ hw₀)).comp w₀
      (branch_differentiableAt θ hslit).mdifferentiableAt
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hw₀] with w hw
    exact hindep 0 θ w hw
  let A : ConfAnnulus Y :=
    { r₁ := Real.exp (-(2 * π ^ 2 / ℓ))
      r₂ := 1
      pos := hr
      lt := hr'
      e := fun w => q (branch ℓ 0 w)
      inj := hinj
      holo := hholo }
  refine ⟨A, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨_, branch_mem hℓ 0 hw, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      have hm := hqMap_mem hℓ hz
      refine ⟨hqMap ℓ z, hm, ?_⟩
      obtain ⟨k, hk⟩ := hqMap_eq_iff hℓ (ne_zero_of_mem_upperHalf' (branch_mem hℓ 0 hm))
        (ne_zero_of_mem_upperHalf' hz) (hqMap_branch hℓ 0 hm)
      show q (branch ℓ 0 (hqMap ℓ z)) = q z
      rw [hk]; exact dilation_zpow_invariant hinv k hz
  · rw [ConfAnnulus.mod_eq]
    congr 1
    show Real.log (1 / Real.exp (-(2 * π ^ 2 / ℓ))) / (2 * π) = π / ℓ
    rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
    field_simp

end Thurston
