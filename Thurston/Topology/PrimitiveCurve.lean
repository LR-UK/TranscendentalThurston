module

public import Thurston.Topology.JordanWinding

@[expose] public section

/-! # The winding exponent of a simple curve in an annular covering -/

open Set Filter Topology Complex TauCeti

noncomputable section

namespace Thurston

/-- A simple loop whose lift in upper half-plane coordinates returns by a nonzero power
of the deck dilation winds once, up to orientation, in the quotient annulus. -/
theorem winding_exponent_eq_one_or_neg_one_of_simple {Y : Type*} [TopologicalSpace Y]
    (β : C(Circle, Y)) (hβ : Function.Injective β)
    {ℓ : ℝ} (hℓ : 0 < ℓ) {m : ℤ} (hm : m ≠ 0) {f : ℝ → ℂ} (hf : Continuous f)
    (hfim : ∀ s, 0 < (f s).im)
    (hper : ∀ s, f (s + 1) = (Real.exp ((m : ℝ) * ℓ) : ℂ) * f s)
    (p : ℂ → Y) (hπ : ∀ s : ℝ, p (hqMap ℓ (f s)) = β (Circle.exp (2 * Real.pi * s))) :
    m = 1 ∨ m = -1 := by
  have hπpos : 0 < 2 * Real.pi := by positivity
  let F : ℝ → ℂ := fun s => hqMap ℓ (f s)
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun s =>
    (continuousAt_hqMap (hfim s)).comp hf.continuousAt
  have hFper : Function.Periodic F 1 := fun s => by
    change hqMap ℓ (f (s + 1)) = hqMap ℓ (f s)
    rw [hper, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_intCast]
    exact hqMap_dilate hℓ m (ne_zero_of_mem_upperHalf' (hfim s))
  have hq : Topology.IsQuotientMap Circle.exp :=
    Circle.isCoveringMap_exp.isQuotientMap (fun z => ⟨_, Circle.exp_arg z⟩)
  let g : C(ℝ, ℂ) := ⟨fun t => F (t / (2 * Real.pi)), hFc.comp (continuous_id.div_const _)⟩
  have hfac : Function.FactorsThrough g Circle.exp := fun a b hab => by
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 hab
    change F (a / (2 * Real.pi)) = F (b / (2 * Real.pi))
    have h : a / (2 * Real.pi) = b / (2 * Real.pi) + n := by
      rw [hn, add_div, mul_div_cancel_right₀ _ hπpos.ne']
    rw [h]
    simpa using hFper.int_mul n (b / (2 * Real.pi))
  let α : C(Circle, ℂ) := hq.lift g hfac
  have hα (s : ℝ) : α (Circle.exp (2 * Real.pi * s)) = F s := by
    have h := DFunLike.congr_fun (hq.lift_comp g hfac) (2 * Real.pi * s)
    change α (Circle.exp (2 * Real.pi * s)) = F ((2 * Real.pi * s) / (2 * Real.pi)) at h
    rwa [mul_div_cancel_left₀ _ hπpos.ne'] at h
  have hsurj (z : Circle) : ∃ s : ℝ, Circle.exp (2 * Real.pi * s) = z :=
    ⟨Complex.arg z / (2 * Real.pi), by rw [mul_div_cancel₀ _ hπpos.ne', Circle.exp_arg]⟩
  have hinj : Function.Injective α := by
    intro a b he
    obtain ⟨s, rfl⟩ := hsurj a
    obtain ⟨t, rfl⟩ := hsurj b
    apply hβ
    rw [← hπ s, ← hπ t]
    exact congrArg p (by simpa only [hα] using he)
  let L : ℝ → ℂ := fun s => 2 * Real.pi * I * log (f s) / (ℓ : ℂ)
  have hLc : Continuous L := continuous_iff_continuousAt.2 fun s => by
    have hs : f s ∈ slitPlane := Or.inr (hfim s).ne'
    exact (continuousAt_const.mul ((continuousAt_clog hs).comp hf.continuousAt)).div_const _
  have hL (s : ℝ) : α (Circle.exp (2 * Real.pi * s)) = exp (L s) := hα s
  have hLper (s : ℝ) : L (s + 1) = L s + 2 * Real.pi * I * m := by
    have hℓ0 : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ.ne'
    dsimp [L]
    rw [hper, log_ofReal_mul (Real.exp_pos _) (ne_zero_of_mem_upperHalf' (hfim s)),
      Real.log_exp, Complex.ofReal_mul, Complex.ofReal_intCast]
    field_simp
    <;> ring
  exact winding_eq_one_or_neg_one α hinj hLc hL hLper hm

end Thurston
