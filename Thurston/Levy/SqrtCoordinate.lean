module

public import Thurston.Levy.NearIdentity
public import Thurston.Modulus.AnnulusDegree
public import TauCeti.Analysis.Contour.Primitive
public import TauCeti.Analysis.Complex.Sqrt
public import Mathlib.Analysis.Complex.SqrtDeriv

@[expose] public section

/-! # The square-root coordinate on a collar (`thm:levy`, case `δ > 0`; Option 3, Stage 7.3)

Manuscript: "On the strip `3 log L < u < L - 3 log L` we have `φ/a = 1 + O(L^{-2})`. Its square
root close to `1` is periodic. Take a primitive on the universal strip and multiply by a constant
`1 + O(L^{-2})` to make its increment under `w ↦ w + 2πi` equal to `2πi`. The derivative differs
from `1` by `O(L^{-2})`. Integration on line segments proves injectivity on the convex strip."

**Theorem** (`exists_flat_coordinate`). Let `φ` be holomorphic and `2πi`-periodic on the strip
`A < Re w < B`, with `|φ/a - 1| ≤ η ≤ 1/8`. Then there are `F` and a constant `κ` with
`|κ - 1| ≤ η` such that, on the strip,
- `F` is holomorphic and injective;
- `F(w + 2πi) = F(w) + 2πi`;
- `|F' - 1| ≤ 4η`;
- `φ = a κ² F'²`.

So in the coordinate `F` the differential `φ dw²` is the constant multiple `a κ² dF²` of the
Euclidean one, and the quotient by `2πi` is a flat cylinder.

Tools: Mathlib's `Complex.sqrt` and `differentiableAt_sqrt`; Tau Ceti's `sq_sqrt`,
`sqrt_re_nonneg` and primitives on star-convex domains
(`TauCeti.Contour.isExactOn_of_starConvex`); the near-identity lemmas of `NearIdentity`.
-/

open Set Complex
open scoped Real

noncomputable section

namespace Thurston

/-- `|√x - 1| ≤ |x - 1|` for the principal square root. -/
theorem norm_sqrt_sub_one_le (x : ℂ) : ‖sqrt x - 1‖ ≤ ‖x - 1‖ := by
  have hre : 1 ≤ (sqrt x + 1).re := by
    rw [add_re, one_re]; linarith [sqrt_re_nonneg x]
  have hn : 1 ≤ ‖sqrt x + 1‖ := hre.trans (re_le_norm _)
  have hprod : (sqrt x - 1) * (sqrt x + 1) = x - 1 := by
    rw [show (sqrt x - 1) * (sqrt x + 1) = sqrt x ^ 2 - 1 by ring, sq_sqrt]
  calc ‖sqrt x - 1‖ ≤ ‖sqrt x - 1‖ * ‖sqrt x + 1‖ :=
        le_mul_of_one_le_right (norm_nonneg _) hn
    _ = ‖x - 1‖ := by rw [← norm_mul, hprod]

theorem mem_slitPlane_of_norm_sub_one_lt {x : ℂ} (h : ‖x - 1‖ < 1) : x ∈ slitPlane := by
  have : |(x - 1).re| < 1 := (abs_re_le_norm _).trans_lt h
  rw [sub_re, one_re] at this
  exact Or.inl (by linarith [(abs_lt.1 this).1])

/-- **The square-root coordinate.** -/
theorem exists_flat_coordinate {A B η : ℝ} {φ : ℂ → ℂ} {a : ℂ} (hAB : A < B) (ha : a ≠ 0)
    (hφ : DifferentiableOn ℂ φ (strip A B))
    (hper : ∀ w ∈ strip A B, φ (w + 2 * π * I) = φ w)
    (hη : η ≤ 1 / 8) (hclose : ∀ w ∈ strip A B, ‖φ w / a - 1‖ ≤ η) :
    ∃ (F : ℂ → ℂ) (κ : ℂ), κ ≠ 0 ∧ ‖κ - 1‖ ≤ η ∧ DifferentiableOn ℂ F (strip A B) ∧
      InjOn F (strip A B) ∧ (∀ w ∈ strip A B, F (w + 2 * π * I) = F w + 2 * π * I) ∧
      (∀ w ∈ strip A B, ‖deriv F w - 1‖ ≤ 4 * η) ∧
      (∀ w ∈ strip A B, a * κ ^ 2 * deriv F w ^ 2 = φ w) := by
  set S := strip A B with hS
  have hSo : IsOpen S := isOpen_strip A B
  have hSc : Convex ℝ S := convex_strip A B
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hclose (((A + B) / 2 : ℝ) : ℂ) (by
    simp only [hS, strip, mem_setOf_eq, ofReal_re]; constructor <;> linarith))
  set x₀ : ℂ := (((A + B) / 2 : ℝ) : ℂ) with hx₀
  have hx₀S : x₀ ∈ S := by
    simp only [hS, hx₀, strip, mem_setOf_eq, ofReal_re]; constructor <;> linarith
  have hshift : ∀ w ∈ S, w + 2 * π * I ∈ S := fun w hw => by
    simpa [hS, strip] using hw
  have hslit : ∀ w ∈ S, φ w / a ∈ slitPlane := fun w hw =>
    mem_slitPlane_of_norm_sub_one_lt ((hclose w hw).trans_lt (by linarith))
  -- the square root `ψ = √(φ/a)`
  have hψd : DifferentiableOn ℂ (fun w => sqrt (φ w / a)) S := fun w hw =>
    DifferentiableAt.comp_differentiableWithinAt (g := sqrt) w (differentiableAt_sqrt (hslit w hw))
      ((hφ w hw).div_const a)
  set ψ : ℂ → ℂ := fun w => sqrt (φ w / a) with hψ
  have hψ1 : ∀ w ∈ S, ‖ψ w - 1‖ ≤ η := fun w hw =>
    (norm_sqrt_sub_one_le _).trans (hclose w hw)
  have hψper : ∀ w ∈ S, ψ (w + 2 * π * I) = ψ w := fun w hw => by
    simp only [hψ, hper w hw]
  -- a primitive `G` on the strip
  obtain ⟨G, hG⟩ := TauCeti.Contour.isExactOn_of_starConvex hSo (hSc.starConvex hx₀S) hψd
  have hGd : DifferentiableOn ℂ G S := fun w hw => (hG w hw).differentiableAt.differentiableWithinAt
  have hGderiv : ∀ w ∈ S, deriv G w = ψ w := fun w hw => (hG w hw).deriv
  -- the period `G(w + 2πi) - G(w)` is constant
  set D : ℂ → ℂ := fun w => G (w + 2 * π * I) - G w with hD
  have hDd : ∀ w ∈ S, HasDerivAt D 0 w := fun w hw => by
    have h1 : HasDerivAt (fun w => G (w + 2 * π * I)) (ψ (w + 2 * π * I)) w := by
      exact (hG _ (hshift w hw)).comp_add_const w (2 * π * I)
    have := h1.sub (hG w hw)
    rw [hψper w hw, sub_self] at this
    exact this
  have hDconst : ∀ w ∈ S, D w = D x₀ := fun w hw =>
    hSo.is_const_of_deriv_eq_zero hSc.isPreconnected
      (fun z hz => (hDd z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hDd z hz).deriv) hw hx₀S
  have h2πI : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  set κ : ℂ := D x₀ / (2 * π * I) with hκ
  -- `|κ - 1| ≤ η` by the displacement lemma for `G`
  have hκ1 : ‖κ - 1‖ ≤ η := by
    have h := norm_sub_sub_le_of_norm_deriv_sub_one_le hSc hSo hGd
      (fun w hw => by rw [hGderiv w hw]; exact hψ1 w hw) (hshift x₀ hx₀S) hx₀S
    rw [add_sub_cancel_left] at h
    have hn : ‖(2 * π * I : ℂ)‖ = 2 * π := by
      rw [norm_mul, norm_mul, norm_I, mul_one, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
    rw [hn] at h
    have e : κ - 1 = (D x₀ - 2 * π * I) / (2 * π * I) := by
      rw [hκ]; field_simp
    rw [e, norm_div, hn, div_le_iff₀ Real.two_pi_pos]
    simpa [hD, mul_comm] using h
  have hκ0 : κ ≠ 0 := by
    intro h; rw [h, zero_sub, norm_neg, norm_one] at hκ1; linarith
  have hκn : 7 / 8 ≤ ‖κ‖ := by
    have := norm_sub_norm_le (1 : ℂ) (1 - κ)
    rw [sub_sub_cancel, norm_one, norm_sub_rev] at this
    linarith
  -- the normalised coordinate `F = G/κ`
  have hFderiv : ∀ w ∈ S, deriv (fun w => G w / κ) w = ψ w / κ := fun w hw =>
    ((hG w hw).div_const κ).deriv
  have hFbound : ∀ w ∈ S, ‖deriv (fun w => G w / κ) w - 1‖ ≤ 4 * η := by
    intro w hw
    rw [hFderiv w hw, show ψ w / κ - 1 = (ψ w - κ) / κ by field_simp, norm_div]
    have h1 : ‖ψ w - κ‖ ≤ 2 * η := by
      calc ‖ψ w - κ‖ = ‖(ψ w - 1) - (κ - 1)‖ := by ring_nf
        _ ≤ ‖ψ w - 1‖ + ‖κ - 1‖ := norm_sub_le _ _
        _ ≤ 2 * η := by linarith [hψ1 w hw]
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  refine ⟨fun w => G w / κ, κ, hκ0, hκ1, hGd.div_const κ, ?_, ?_, hFbound, ?_⟩
  · -- injectivity
    exact injOn_of_norm_deriv_sub_one_lt hSc fun w hw => (hFbound w hw).trans_lt (by linarith)
  · -- the period
    intro w hw
    have hDw := hDconst w hw
    have hDκ : D x₀ = κ * (2 * π * I) := by rw [hκ]; field_simp
    have e : G (w + 2 * π * I) = G w + κ * (2 * π * I) := by
      rw [← hDκ, ← hDw]; simp only [hD]; ring
    show G (w + 2 * π * I) / κ = G w / κ + 2 * π * I
    rw [e]
    field_simp
  · -- the flat structure `φ = a κ² F'²`
    intro w hw
    have hψsq : ψ w ^ 2 = φ w / a := Complex.sq_sqrt _
    rw [hFderiv w hw, show (ψ w / κ) ^ 2 = ψ w ^ 2 / κ ^ 2 from div_pow _ _ _, hψsq]
    field_simp

/-- Integer periods: `F(w + 2πik) = F(w) + 2πik`. -/
theorem periodic_int {A B : ℝ} {F : ℂ → ℂ}
    (hper : ∀ w ∈ strip A B, F (w + 2 * π * I) = F w + 2 * π * I) (k : ℤ) :
    ∀ w ∈ strip A B, F (w + k * (2 * π * I)) = F w + k * (2 * π * I) := by
  induction k using Int.induction_on with
  | zero => intro w _; simp
  | succ j ih =>
    intro w hw
    have hm := add_int_mul_mem_strip hw j
    rw [show w + ((j + 1 : ℤ) : ℂ) * (2 * π * I) = (w + ((j : ℤ) : ℂ) * (2 * π * I)) + 2 * π * I by
      push_cast; ring, hper _ hm, ih w hw]
    push_cast; ring
  | pred j ih =>
    intro w hw
    have hm : w + ((-(j : ℤ) - 1 : ℤ) : ℂ) * (2 * π * I) ∈ strip A B := add_int_mul_mem_strip hw _
    have h := hper _ hm
    rw [show w + ((-(j : ℤ) - 1 : ℤ) : ℂ) * (2 * π * I) + 2 * π * I =
      w + ((-(j : ℤ) : ℤ) : ℂ) * (2 * π * I) by push_cast; ring, ih w hw] at h
    rw [show F (w + ((-(j : ℤ) - 1 : ℤ) : ℂ) * (2 * π * I)) =
      F w + ((-(j : ℤ) : ℤ) : ℂ) * (2 * π * I) - 2 * π * I by rw [h]; ring]
    push_cast; ring

/-- **Uniform displacement.** If `F(w + 2πi) = F(w) + 2πi` and `|F' - 1| ≤ ε` on the strip, then
`|F(w) - w - (F(w₀) - w₀)| ≤ ε (B - A + 2π)` for all `w` in the strip. -/
theorem norm_sub_sub_le_uniform {A B ε : ℝ} {F : ℂ → ℂ} (hε : 0 ≤ ε)
    (hd : DifferentiableOn ℂ F (strip A B))
    (hper : ∀ w ∈ strip A B, F (w + 2 * π * I) = F w + 2 * π * I)
    (hder : ∀ w ∈ strip A B, ‖deriv F w - 1‖ ≤ ε) {w₀ : ℂ} (hw₀ : w₀ ∈ strip A B) :
    ∀ w ∈ strip A B, ‖F w - w - (F w₀ - w₀)‖ ≤ ε * (B - A + 2 * π) := by
  intro w hw
  -- move `w` into the period band of `w₀`
  set k : ℤ := ⌊(w.im - w₀.im) / (2 * π)⌋ with hk
  set w' := w + ((-k : ℤ) : ℂ) * (2 * π * I) with hw'
  have hw'S : w' ∈ strip A B := add_int_mul_mem_strip hw _
  have hFw' : F w' - w' = F w - w := by
    rw [hw', periodic_int hper (-k) w hw]; ring
  have him : 0 ≤ w'.im - w₀.im ∧ w'.im - w₀.im < 2 * π := by
    have h2π := Real.two_pi_pos
    have hfl := Int.floor_le ((w.im - w₀.im) / (2 * π))
    have hlt := Int.lt_floor_add_one ((w.im - w₀.im) / (2 * π))
    have e : w'.im = w.im - k * (2 * π) := by
      simp [hw', mul_comm]
      ring
    rw [e]
    constructor
    · have := (le_div_iff₀ h2π).1 hfl; linarith
    · have := (div_lt_iff₀ h2π).1 hlt; linarith
  have hre : |w'.re - w₀.re| ≤ B - A := by
    obtain ⟨h1, h2⟩ := hw'S; obtain ⟨h3, h4⟩ := hw₀
    rw [abs_le]; constructor <;> linarith
  have hdist : ‖w' - w₀‖ ≤ B - A + 2 * π := by
    calc ‖w' - w₀‖ ≤ |(w' - w₀).re| + |(w' - w₀).im| := norm_le_abs_re_add_abs_im _
      _ ≤ (B - A) + 2 * π := by
          rw [sub_re, sub_im, abs_of_nonneg him.1]
          linarith [him.2]
  have h := norm_sub_sub_le_of_norm_deriv_sub_one_le (convex_strip A B) (isOpen_strip A B) hd
    hder hw'S hw₀
  rw [← hFw']
  calc ‖F w' - w' - (F w₀ - w₀)‖ = ‖F w' - F w₀ - (w' - w₀)‖ := by ring_nf
    _ ≤ ε * ‖w' - w₀‖ := h
    _ ≤ ε * (B - A + 2 * π) := mul_le_mul_of_nonneg_left hdist hε

/-- **The image contains the trimmed strip.** If moreover `ε (B - A + 2π) < 1`, then every `q`
with `A + 1 < Re (q - c) < B - 1`, where `c = F(w₀) - w₀`, is a value of `F` on the strip. -/
theorem mem_image_of_trimmed {A B ε : ℝ} {F : ℂ → ℂ} (hε : 0 ≤ ε)
    (hd : DifferentiableOn ℂ F (strip A B))
    (hper : ∀ w ∈ strip A B, F (w + 2 * π * I) = F w + 2 * π * I)
    (hder : ∀ w ∈ strip A B, ‖deriv F w - 1‖ ≤ ε) {w₀ : ℂ} (hw₀ : w₀ ∈ strip A B)
    (hsmall : ε * (B - A + 2 * π) < 1) {q : ℂ}
    (hq : A + 1 < (q - (F w₀ - w₀)).re ∧ (q - (F w₀ - w₀)).re < B - 1) :
    q ∈ F '' strip A B := by
  set c := F w₀ - w₀
  set p := q - c
  have hball : Metric.closedBall p 1 ⊆ strip A B := by
    intro z hz
    have h := (abs_re_le_norm (z - p)).trans (Metric.mem_closedBall.1 hz |>.trans_eq' (by
      rw [dist_eq_norm]))
    rw [sub_re, abs_le] at h
    exact ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have hF : AnalyticOnNhd ℂ F (Metric.closedBall p 1) := fun z hz =>
    hd.analyticAt ((isOpen_strip A B).mem_nhds (hball hz))
  have hunif := norm_sub_sub_le_uniform hε hd hper hder hw₀
  obtain ⟨z, hz, hFz⟩ := exists_eq_of_norm_sub_lt hF (fun z hz =>
    (hunif z (hball (Metric.sphere_subset_closedBall hz))).trans_lt hsmall) one_pos
  refine ⟨z, hball (Metric.ball_subset_closedBall hz), ?_⟩
  rw [hFz]; exact sub_add_cancel q c

end Thurston
