module

public import Thurston.Analysis.BeltramiTransition
public import LiZhongQC.Ch01.S09_AnalyticProperties

@[expose] public section

/-! # Quasiconformal maps are absolutely continuous on almost every circle (Stage 6 input)

`lem:area` uses that the pulled-back transverse covector norm is an admissible density, via
"absolute continuity on almost every parallel circle". For a `K`-quasiconformal map this follows
from the ACL property (Li–Zhong, Theorem 9.1, `thm9_1_isACL`) in log-polar coordinates.

**Theorem** (`ae_absolutelyContinuous_circle`). Let `f` be `K`-QC on `r₁ < |z| < r₂` (`r₁ > 0`)
and `a < b < a + 2π`. For almost every `s ∈ (log r₁, log r₂)`, the map
`θ ↦ f(e^{s + iθ})` is absolutely continuous on `[a, b]`.

**Proof.** On the open rectangle `(log r₁, log r₂) × (a - δ, b + δ)`, of height `< 2π`, the
exponential is conformal and injective. So `f ∘ exp` is `K`-QC there (`isKQC_comp_conformal`),
hence ACL. Exhaust `(log r₁, log r₂)` by compact subintervals.
-/

open Set Complex MeasureTheory LiZhongQC
open scoped Real

noncomputable section

namespace Thurston

theorem isOpen_openRect (a b c d : ℝ) : IsOpen (openRect a b c d) := by
  have h1 : IsOpen {z : ℂ | a < z.re} := isOpen_lt continuous_const continuous_re
  have h2 : IsOpen {z : ℂ | z.re < b} := isOpen_lt continuous_re continuous_const
  have h3 : IsOpen {z : ℂ | c < z.im} := isOpen_lt continuous_const continuous_im
  have h4 : IsOpen {z : ℂ | z.im < d} := isOpen_lt continuous_im continuous_const
  have : openRect a b c d =
      {z : ℂ | a < z.re} ∩ ({z : ℂ | z.re < b} ∩ ({z : ℂ | c < z.im} ∩ {z : ℂ | z.im < d})) := by
    ext z; simp [openRect]
  rw [this]; exact h1.inter (h2.inter (h3.inter h4))

/-- `exp` is injective on a horizontal strip of height `< 2π`. -/
theorem injOn_exp_of_im {c d : ℝ} (hcd : d - c ≤ 2 * π) :
    InjOn exp {z : ℂ | c < z.im ∧ z.im < d} := by
  intro z hz w hw h
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h
  have him : z.im = w.im + n * (2 * π) := by
    have := congrArg Complex.im hn
    simpa using this
  have hn0 : n = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
      have : (1 : ℤ) ≤ |n| := Int.one_le_abs hne
      exact_mod_cast this
    have h2 : |z.im - w.im| < 2 * π := by
      rw [abs_lt]; constructor <;> linarith [hz.1, hz.2, hw.1, hw.2]
    rw [him, add_sub_cancel_left, abs_mul, abs_of_pos Real.two_pi_pos] at h2
    nlinarith [Real.two_pi_pos]
  rw [hn, hn0]; simp

/-- **Quasiconformal maps are absolutely continuous on almost every circle.** -/
theorem ae_absolutelyContinuous_circle {f : ℂ → ℂ} {r₁ r₂ K : ℝ} (h0 : 0 < r₁) (h12 : r₁ < r₂)
    (hf : IsKQC f (annulus r₁ r₂) K) {a b : ℝ} (hab : a < b) (h2π : b - a < 2 * π) :
    ∀ᵐ s : ℝ ∂(volume.restrict (Ioo (Real.log r₁) (Real.log r₂))),
      AbsolutelyContinuousOnInterval (fun θ : ℝ => f (exp ((s : ℂ) + (θ : ℂ) * I))) a b := by
  set L₁ := Real.log r₁
  set L₂ := Real.log r₂
  set δ := (2 * π - (b - a)) / 4 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  set D := openRect L₁ L₂ (a - δ) (b + δ) with hD
  have hDo : IsOpen D := isOpen_openRect _ _ _ _
  have hexpD : exp '' D ⊆ annulus r₁ r₂ := by
    rintro _ ⟨z, hz, rfl⟩
    show r₁ < ‖exp z‖ ∧ ‖exp z‖ < r₂
    rw [norm_exp]
    have hr₂ : 0 < r₂ := h0.trans h12
    constructor
    · rw [← Real.exp_log h0]; exact Real.exp_lt_exp.2 hz.1
    · rw [← Real.exp_log hr₂]; exact Real.exp_lt_exp.2 hz.2.1
  have hinj : InjOn exp D := (injOn_exp_of_im (c := a - δ) (d := b + δ) (by rw [hδ]; linarith)).mono
    fun z (hz : z ∈ D) => (⟨hz.2.2.1, hz.2.2.2⟩ : a - δ < z.im ∧ z.im < b + δ)
  have hqc : IsKQC (f ∘ exp) D K :=
    isKQC_comp_conformal hDo differentiable_exp.differentiableOn hinj hexpD hf
  have hacl := thm9_1_isACL hqc
  -- exhaustion
  rcases le_or_gt L₂ L₁ with hL | hL
  · rw [Ioo_eq_empty (not_lt.2 hL), Measure.restrict_empty, ae_zero]; exact Filter.eventually_bot
  set c : ℕ → ℝ := fun n => L₁ + (L₂ - L₁) / (n + 3) with hc
  set d : ℕ → ℝ := fun n => L₂ - (L₂ - L₁) / (n + 3) with hd
  have hpos : ∀ n : ℕ, 0 < (L₂ - L₁) / (n + 3) := fun n => div_pos (by linarith) (by positivity)
  have hsmall : ∀ n : ℕ, (L₂ - L₁) / (n + 3) < (L₂ - L₁) / 2 := fun n =>
    div_lt_div_of_pos_left (by linarith) (by norm_num) (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
  have hcd : ∀ n, c n < d n := fun n => by simp only [hc, hd]; linarith [hsmall n]
  have hrect : ∀ n, closedRect (c n) (d n) a b ⊆ D := fun n z hz => by
    obtain ⟨h1, h2, h3, h4⟩ := hz
    exact ⟨by simp only [hc] at h1; linarith [hpos n], by simp only [hd] at h2; linarith [hpos n],
      by linarith, by linarith⟩
  have hn : ∀ n, ∀ᵐ s : ℝ ∂(volume.restrict (Ioo (c n) (d n))),
      AbsolutelyContinuousOnInterval (fun θ : ℝ => f (exp ((s : ℂ) + (θ : ℂ) * I))) a b :=
    fun n => (hacl.2 (c n) (d n) a b (hcd n) hab (hrect n)).1
  have hU : Ioo L₁ L₂ ⊆ ⋃ n, Ioo (c n) (d n) := by
    intro x hx
    obtain ⟨n, hn⟩ := exists_nat_gt ((L₂ - L₁) / min (x - L₁) (L₂ - x))
    have hm : 0 < min (x - L₁) (L₂ - x) := lt_min (by linarith [hx.1]) (by linarith [hx.2])
    have h3 : (L₂ - L₁) / (n + 3) < min (x - L₁) (L₂ - x) := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hm] at hn
      nlinarith [hm]
    refine mem_iUnion.2 ⟨n, ?_, ?_⟩
    · simp only [hc]; linarith [min_le_left (x - L₁) (L₂ - x)]
    · simp only [hd]; linarith [min_le_right (x - L₁) (L₂ - x)]
  exact ae_restrict_of_ae_restrict_of_subset hU ((ae_restrict_iUnion_iff _ _).2 hn)

end Thurston
