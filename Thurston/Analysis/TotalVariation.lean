module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! # The total-variation estimate `eq:variation` (`lem:area`; Option 3, Stage 6.1)

**Theorem** (`integral_abs_sub_le_variation`). On a measure space, let `b, ρ ≥ 0` be square
integrable and `g` integrable, with `c > 0`. Suppose
- `c b² ≤ g` almost everywhere (in the paper `e^{2s} b² dA ≤ e^{2t} h^*|r_t|`);
- `∫ g = E_t` and `c ∫ ρ² = E_s ≥ 0`;
- `∫ (b - ρ)² ≤ 2 (∫ b² - ∫ ρ²)`, the midpoint inequality `eq:midpoint`, proved in
  `norm_sub_sq_le_of_forall_norm_le` for the minimiser `ρ = ρ_s`;
- `E_t ≤ E`.

Then
  `∫ |g - c ρ²| ≤ (E_t - E_s) + 2 √(2 E (E_t - E_s))`,
which is `eq:variation`, since the total variation of `ν_t - ν_s` is the integral of the absolute
density difference.

**Proof.** Pointwise, `|g - cρ²| ≤ (g - cb²) + c|b - ρ||b + ρ|`, and
`2|b - ρ||b + ρ| ≤ λ(b - ρ)² + (b + ρ)²/λ` for every `λ > 0`. Integrating and using the midpoint
inequality and `(b + ρ)² ≤ 2b² + 2ρ²` gives `≤ (E_t - E_s) + λ(E_t - E_s) + 2E/λ` for every
`λ > 0`. Optimising in `λ` (`le_two_sqrt_mul_of_forall`) gives the result.
-/

open MeasureTheory

noncomputable section

namespace Thurston

/-- If `X ≤ λ a + B/λ` for every `λ > 0`, then `X ≤ 2 √(a B)`. -/
theorem le_two_sqrt_mul_of_forall {X a B : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B)
    (h : ∀ l : ℝ, 0 < l → X ≤ l * a + B / l) : X ≤ 2 * Real.sqrt (a * B) := by
  rcases ha.eq_or_lt with ha0 | ha0
  · -- `a = 0`: `X ≤ B/λ` for all `λ`
    rw [← ha0, zero_mul, Real.sqrt_zero, mul_zero]
    by_contra hX
    push Not at hX
    have hpos : 0 < 2 * B / X + 1 := by positivity
    have h1 := h (2 * B / X + 1) hpos
    rw [← ha0, mul_zero, zero_add, le_div_iff₀ hpos] at h1
    have e : X * (2 * B / X + 1) = 2 * B + X := by field_simp
    linarith
  rcases hB.eq_or_lt with hB0 | hB0
  · rw [← hB0, mul_zero, Real.sqrt_zero, mul_zero]
    by_contra hX
    push Not at hX
    have := h (X / (2 * a)) (by positivity)
    rw [← hB0, zero_div, add_zero, div_mul_eq_mul_div, mul_div_assoc,
      div_mul_cancel_right₀ ha0.ne'] at this
    linarith
  -- both positive: `λ = √B / √a`
  have hsa := Real.sqrt_pos.2 ha0
  have hsB := Real.sqrt_pos.2 hB0
  have h1 := h (Real.sqrt B / Real.sqrt a) (div_pos hsB hsa)
  have e1 : Real.sqrt B / Real.sqrt a * a = Real.sqrt a * Real.sqrt B := by
    field_simp
    rw [Real.sq_sqrt ha]
  have e2 : B / (Real.sqrt B / Real.sqrt a) = Real.sqrt a * Real.sqrt B := by
    field_simp
    rw [Real.sq_sqrt hB]
  rw [e1, e2] at h1
  rw [Real.sqrt_mul ha]
  linarith

/-- **The total-variation estimate `eq:variation`.** -/
theorem integral_abs_sub_le_variation {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {b ρ g : α → ℝ} (hb : Measurable b) (hρ : Measurable ρ) (hgm : Measurable g)
    (hg : Integrable g μ) (hb2 : Integrable (fun x => b x ^ 2) μ)
    (hρ2 : Integrable (fun x => ρ x ^ 2) μ) {c Es Et E : ℝ} (hc : 0 < c)
    (hdom : ∀ᵐ x ∂μ, c * b x ^ 2 ≤ g x)
    (hEt : ∫ x, g x ∂μ = Et) (hEs : c * ∫ x, ρ x ^ 2 ∂μ = Es) (hEs0 : 0 ≤ Es)
    (hmid : ∫ x, (b x - ρ x) ^ 2 ∂μ ≤ 2 * (∫ x, b x ^ 2 ∂μ - ∫ x, ρ x ^ 2 ∂μ))
    (hEtE : Et ≤ E) :
    ∫ x, |g x - c * ρ x ^ 2| ∂μ ≤ (Et - Es) + 2 * Real.sqrt (2 * E * (Et - Es)) := by
  set B := ∫ x, b x ^ 2 ∂μ
  set R := ∫ x, ρ x ^ 2 ∂μ
  set M := c * B
  -- integrability of the auxiliary functions
  have hdm : Integrable (fun x => (b x - ρ x) ^ 2) μ := by
    refine (hb2.const_mul 2 |>.add (hρ2.const_mul 2)).mono'
      ((hb.sub hρ).pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    show _ ≤ 2 * b x ^ 2 + 2 * ρ x ^ 2
    nlinarith [sq_nonneg (b x + ρ x)]
  have hpm : Integrable (fun x => (b x + ρ x) ^ 2) μ := by
    refine (hb2.const_mul 2 |>.add (hρ2.const_mul 2)).mono'
      ((hb.add hρ).pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    show _ ≤ 2 * b x ^ 2 + 2 * ρ x ^ 2
    nlinarith [sq_nonneg (b x - ρ x)]
  have hgρ : Integrable (fun x => |g x - c * ρ x ^ 2|) μ :=
    (hg.sub (hρ2.const_mul c)).abs
  -- `M ≤ E_t`
  have hMEt : M ≤ Et := by
    show c * ∫ x, b x ^ 2 ∂μ ≤ Et
    rw [← hEt, ← integral_const_mul]
    exact integral_mono_ae (hb2.const_mul c) hg hdom
  -- `E_s ≤ M`
  have hD0 : 0 ≤ ∫ x, (b x - ρ x) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have hRB : R ≤ B := by linarith
  have hEsM : Es ≤ M := by rw [← hEs]; exact mul_le_mul_of_nonneg_left hRB hc.le
  -- `∫ (b + ρ)² ≤ 2 (B + R)`
  have hP : ∫ x, (b x + ρ x) ^ 2 ∂μ ≤ 2 * (B + R) := by
    rw [mul_add, ← integral_const_mul, ← integral_const_mul, ← integral_add (hb2.const_mul 2)
      (hρ2.const_mul 2)]
    exact integral_mono hpm ((hb2.const_mul 2).add (hρ2.const_mul 2)) fun x => by
      nlinarith [sq_nonneg (b x - ρ x)]
  have hR0 : 0 ≤ R := integral_nonneg fun x => sq_nonneg _
  have h2E : 0 ≤ 2 * E := by linarith
  suffices key : ∀ l : ℝ, 0 < l →
      ∫ x, |g x - c * ρ x ^ 2| ∂μ - (Et - Es) ≤ l * (Et - Es) + 2 * E / l by
    have h := le_two_sqrt_mul_of_forall (by linarith) h2E key
    rw [show (Et - Es) * (2 * E) = 2 * E * (Et - Es) by ring] at h
    linarith
  intro l hl
  · -- the pointwise bound, integrated
    have hpt : ∀ᵐ x ∂μ, |g x - c * ρ x ^ 2| ≤
        (g x - c * b x ^ 2) + c * (l / 2 * (b x - ρ x) ^ 2 + 1 / (2 * l) * (b x + ρ x) ^ 2) := by
      filter_upwards [hdom] with x hx
      have hamgm : |b x ^ 2 - ρ x ^ 2| ≤
          l / 2 * (b x - ρ x) ^ 2 + 1 / (2 * l) * (b x + ρ x) ^ 2 := by
        rw [show b x ^ 2 - ρ x ^ 2 = (b x - ρ x) * (b x + ρ x) by ring, abs_mul]
        have key : 0 ≤ (l * |b x - ρ x| - |b x + ρ x|) ^ 2 := sq_nonneg _
        have e1 : |b x - ρ x| ^ 2 = (b x - ρ x) ^ 2 := sq_abs _
        have e2 : |b x + ρ x| ^ 2 = (b x + ρ x) ^ 2 := sq_abs _
        have h3 : 2 * l * (|b x - ρ x| * |b x + ρ x|) ≤
            l ^ 2 * (b x - ρ x) ^ 2 + (b x + ρ x) ^ 2 := by nlinarith
        have hl2 : 0 < 2 * l := by positivity
        calc |b x - ρ x| * |b x + ρ x|
            = (2 * l * (|b x - ρ x| * |b x + ρ x|)) / (2 * l) := by field_simp
          _ ≤ (l ^ 2 * (b x - ρ x) ^ 2 + (b x + ρ x) ^ 2) / (2 * l) :=
            div_le_div_of_nonneg_right h3 hl2.le
          _ = l / 2 * (b x - ρ x) ^ 2 + 1 / (2 * l) * (b x + ρ x) ^ 2 := by field_simp
      have htri : |g x - c * ρ x ^ 2| ≤ |g x - c * b x ^ 2| + |c * (b x ^ 2 - ρ x ^ 2)| := by
        rw [show g x - c * ρ x ^ 2 = (g x - c * b x ^ 2) + c * (b x ^ 2 - ρ x ^ 2) by ring]
        exact abs_add_le _ _
      rw [abs_of_nonneg (by linarith : 0 ≤ g x - c * b x ^ 2), abs_mul, abs_of_pos hc] at htri
      nlinarith [mul_le_mul_of_nonneg_left hamgm hc.le]
    have i1 : Integrable (fun x => g x - c * b x ^ 2) μ := hg.sub (hb2.const_mul c)
    have i3 : Integrable (fun x => l / 2 * (b x - ρ x) ^ 2) μ := hdm.const_mul _
    have i4 : Integrable (fun x => 1 / (2 * l) * (b x + ρ x) ^ 2) μ := hpm.const_mul _
    have i34 : Integrable (fun x => l / 2 * (b x - ρ x) ^ 2 + 1 / (2 * l) * (b x + ρ x) ^ 2) μ :=
      i3.add i4
    have i2 : Integrable
        (fun x => c * (l / 2 * (b x - ρ x) ^ 2 + 1 / (2 * l) * (b x + ρ x) ^ 2)) μ :=
      i34.const_mul c
    have hrhs : Integrable (fun x => (g x - c * b x ^ 2) +
        c * (l / 2 * (b x - ρ x) ^ 2 + 1 / (2 * l) * (b x + ρ x) ^ 2)) μ := i1.add i2
    have hint := integral_mono_ae hgρ hrhs hpt
    have hb2c : Integrable (fun x => c * b x ^ 2) μ := hb2.const_mul c
    rw [integral_add i1 i2, integral_sub hg hb2c, integral_const_mul, integral_const_mul,
      integral_add i3 i4,
      integral_const_mul, integral_const_mul, hEt] at hint
    -- arithmetic
    have hD : c * ∫ x, (b x - ρ x) ^ 2 ∂μ ≤ 2 * (Et - Es) := by
      have := mul_le_mul_of_nonneg_left hmid hc.le
      nlinarith
    have hPc : c * ∫ x, (b x + ρ x) ^ 2 ∂μ ≤ 2 * (2 * E) := by
      have := mul_le_mul_of_nonneg_left hP hc.le
      nlinarith
    have h1 : c * (l / 2 * ∫ x, (b x - ρ x) ^ 2 ∂μ) ≤ l * (Et - Es) := by
      nlinarith
    have h2 : c * (1 / (2 * l) * ∫ x, (b x + ρ x) ^ 2 ∂μ) ≤ 2 * E / l := by
      rw [show c * (1 / (2 * l) * ∫ x, (b x + ρ x) ^ 2 ∂μ) =
          (c * ∫ x, (b x + ρ x) ^ 2 ∂μ) / (2 * l) by field_simp]
      rw [div_le_div_iff₀ (by positivity) hl]
      nlinarith
    have : c * (l / 2 * ∫ x, (b x - ρ x) ^ 2 ∂μ + 1 / (2 * l) * ∫ x, (b x + ρ x) ^ 2 ∂μ) ≤
        l * (Et - Es) + 2 * E / l := by
      rw [mul_add]; linarith
    linarith

/-- The unused fraction of area at a regular point: `1 - (cos²(θ/2) + e^{-4u} sin²(θ/2))`. -/
theorem unused_fraction_eq (θ u : ℝ) :
    1 - (Real.cos (θ / 2) ^ 2 + Real.exp (-(4 * u)) * Real.sin (θ / 2) ^ 2) =
      (1 - Real.exp (-(4 * u))) * ((1 - Real.cos θ) / 2) := by
  have h := Real.cos_sq_add_sin_sq (θ / 2)
  have hc : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]; ring_nf
  rw [hc]
  linear_combination (-Real.exp (-(4 * u))) * h

/-- **The angular estimate `eq:angle`**, abstract form. Let `w ≥ 0` be the area density of
`|η_{k,t}|`, `V` the regular part with angle `θ`, and suppose the unused fraction of area
(`1 - (cos²(θ/2) + e^{-4u} sin²(θ/2))` on `V`, and `1 - e^{-2u}` off `V`) has `w`-integral at
most `δ = E_t - E_s`. Then the exterior mass plus the angular defect `∫_V (1 - cos θ) w` is at
most `2δ/(1 - e^{-2u})`. -/
theorem angle_le_of_unused {α : Type*} [MeasurableSpace α] {μ : Measure α} {w θ : α → ℝ}
    {V : Set α} {u δ : ℝ} (hu : 0 < u) (hw : ∀ x, 0 ≤ w x)
    (hint : Integrable (fun x => V.indicator (fun x => 1 - Real.cos (θ x)) x * w x +
      Vᶜ.indicator (fun _ => (1 : ℝ)) x * w x) μ)
    (hint' : Integrable (fun x => V.indicator (fun x => 1 - (Real.cos (θ x / 2) ^ 2 +
      Real.exp (-(4 * u)) * Real.sin (θ x / 2) ^ 2)) x * w x +
      Vᶜ.indicator (fun _ => 1 - Real.exp (-(2 * u))) x * w x) μ)
    (hδ : ∫ x, (V.indicator (fun x => 1 - (Real.cos (θ x / 2) ^ 2 +
      Real.exp (-(4 * u)) * Real.sin (θ x / 2) ^ 2)) x * w x +
      Vᶜ.indicator (fun _ => 1 - Real.exp (-(2 * u))) x * w x) ∂μ ≤ δ) :
    ∫ x, (V.indicator (fun x => 1 - Real.cos (θ x)) x * w x +
      Vᶜ.indicator (fun _ => (1 : ℝ)) x * w x) ∂μ ≤ 2 / (1 - Real.exp (-(2 * u))) * δ := by
  set k := 1 - Real.exp (-(2 * u)) with hk
  have hk0 : 0 < k := by
    rw [hk, sub_pos, show (1 : ℝ) = Real.exp 0 from Real.exp_zero.symm, Real.exp_lt_exp]
    linarith
  have hk4 : k ≤ 1 - Real.exp (-(4 * u)) := by
    rw [hk]; have := Real.exp_le_exp.2 (show -(4 * u) ≤ -(2 * u) by linarith); linarith
  have hpt : ∀ x, V.indicator (fun x => 1 - Real.cos (θ x)) x * w x +
      Vᶜ.indicator (fun _ => (1 : ℝ)) x * w x ≤
      2 / k * (V.indicator (fun x => 1 - (Real.cos (θ x / 2) ^ 2 +
        Real.exp (-(4 * u)) * Real.sin (θ x / 2) ^ 2)) x * w x +
        Vᶜ.indicator (fun _ => 1 - Real.exp (-(2 * u))) x * w x) := by
    intro x
    by_cases hx : x ∈ V
    · have hx' : x ∉ Vᶜ := fun h => h hx
      simp only [Set.indicator_of_mem hx, Set.indicator_of_notMem hx', zero_mul, add_zero]
      rw [unused_fraction_eq]
      have hc : 0 ≤ 1 - Real.cos (θ x) := by linarith [Real.cos_le_one (θ x)]
      have : (1 - Real.cos (θ x)) * w x ≤
          2 / k * ((1 - Real.exp (-(4 * u))) * ((1 - Real.cos (θ x)) / 2) * w x) := by
        rw [show 2 / k * ((1 - Real.exp (-(4 * u))) * ((1 - Real.cos (θ x)) / 2) * w x) =
          ((1 - Real.exp (-(4 * u))) / k) * ((1 - Real.cos (θ x)) * w x) by field_simp]
        have h1 : 1 ≤ (1 - Real.exp (-(4 * u))) / k := by rw [le_div_iff₀ hk0]; linarith
        nlinarith [mul_nonneg hc (hw x)]
      exact this
    · have hx' : x ∈ Vᶜ := hx
      simp only [Set.indicator_of_notMem hx, Set.indicator_of_mem hx', zero_mul, zero_add]
      rw [← hk, show 2 / k * (k * w x) = 2 * w x by field_simp]
      linarith [hw x]
  calc _ ≤ ∫ x, 2 / k * (V.indicator (fun x => 1 - (Real.cos (θ x / 2) ^ 2 +
        Real.exp (-(4 * u)) * Real.sin (θ x / 2) ^ 2)) x * w x +
        Vᶜ.indicator (fun _ => 1 - Real.exp (-(2 * u))) x * w x) ∂μ :=
        integral_mono hint (hint'.const_mul _) hpt
    _ = 2 / k * ∫ x, (V.indicator (fun x => 1 - (Real.cos (θ x / 2) ^ 2 +
        Real.exp (-(4 * u)) * Real.sin (θ x / 2) ^ 2)) x * w x +
        Vᶜ.indicator (fun _ => 1 - Real.exp (-(2 * u))) x * w x) ∂μ := integral_const_mul _ _
    _ ≤ 2 / k * δ := by gcongr

end Thurston
