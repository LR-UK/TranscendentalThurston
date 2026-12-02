module

public import Thurston.Modulus.SerialFamily

@[expose] public section

/-! # A flat cylinder is an embedded annulus of modulus `w/ℓ` (Stage 5, cylinder supply)

Let `S = {0 < Im ζ < w}` and let `F : S → X` be holomorphic, `ℓ`-periodic, and injective modulo
`ℓ`. In the natural coordinate of a quadratic differential this is a flat cylinder of height `w`
and circumference `ℓ`. A degree-`d` lift of it has period `dℓ`.

**Theorem** (`ConfAnnulus.ofPeriodic`, `mod_ofPeriodic`, `image_ofPeriodic`). The map
`z ↦ F((ℓ/2πi) log z)` on `e^{-2πw/ℓ} < |z| < 1` is an embedded annulus of modulus `w/ℓ` with image
`F(S)`.

**Proof.** `(ℓ/2πi) log z` lies in `S` exactly on this annulus. Different branches of the logarithm
differ by `2πi n`, so by periodicity the choice of branch does not matter. Near the negative real
axis use the branch `log(-z) + πi`. Injectivity modulo `ℓ` turns into injectivity in `z`.
-/

open Set Filter Topology Complex
open scoped Manifold ENNReal

noncomputable section

namespace Thurston

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The horizontal strip `0 < Im ζ < w`. -/
def flatStrip (w : ℝ) : Set ℂ := {ζ | 0 < ζ.im ∧ ζ.im < w}

theorem flatStrip_add_real {w : ℝ} {ζ : ℂ} (hζ : ζ ∈ flatStrip w) (a : ℝ) :
    ζ + a ∈ flatStrip w := by
  simpa [flatStrip] using hζ

theorem flatStrip_add_int_mul {w : ℝ} {ζ : ℂ} (hζ : ζ ∈ flatStrip w) (n : ℤ) (ℓ : ℝ) :
    ζ + n * ℓ ∈ flatStrip w := by
  simpa [flatStrip] using hζ

/-- Integer periods. -/
theorem periodic_int_of_strip {w ℓ : ℝ} {F : ℂ → X}
    (hper : ∀ ζ ∈ flatStrip w, F (ζ + ℓ) = F ζ) (n : ℤ) :
    ∀ ζ ∈ flatStrip w, F (ζ + n * ℓ) = F ζ := by
  induction n using Int.induction_on with
  | zero => intro ζ _; simp
  | succ n ih =>
    intro ζ hζ
    rw [show ζ + ((n + 1 : ℤ) : ℂ) * ℓ = (ζ + (n : ℤ) * ℓ) + ℓ by push_cast; ring,
      hper _ (flatStrip_add_int_mul hζ n ℓ), ih ζ hζ]
  | pred n ih =>
    intro ζ hζ
    have hξ := flatStrip_add_int_mul hζ (-(n : ℤ) - 1) ℓ
    rw [← hper _ hξ, show ζ + ((-(n : ℤ) - 1 : ℤ) : ℂ) * ℓ + ℓ = ζ + ((-(n : ℤ) : ℤ) : ℂ) * ℓ by
      push_cast; ring, ih ζ hζ]

/-- The strip coordinate `(ℓ/2πi) log z`. -/
def stripCoord (ℓ : ℝ) (z : ℂ) : ℂ := ℓ * log z / (2 * Real.pi * I)

theorem two_pi_I_ne_zero : (2 * Real.pi * I : ℂ) ≠ 0 := by
  simp [Real.pi_ne_zero, I_ne_zero]

theorem stripCoord_im (ℓ : ℝ) (z : ℂ) :
    (stripCoord ℓ z).im = -(ℓ / (2 * Real.pi)) * Real.log ‖z‖ := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have e : stripCoord ℓ z = -(I * (((ℓ / (2 * Real.pi) : ℝ) : ℂ) * log z)) := by
    unfold stripCoord
    rw [div_eq_iff two_pi_I_ne_zero]
    push_cast
    field_simp
    ring_nf
    rw [I_sq]; ring
  rw [e, neg_im, mul_im, I_re, I_im, zero_mul, one_mul, zero_add, re_ofReal_mul, log_re]
  ring

/-- The annulus `e^{-2πw/ℓ} < |z| < 1`. -/
theorem stripCoord_mem {w ℓ : ℝ} (hℓ : 0 < ℓ) {z : ℂ}
    (hz : z ∈ LiZhongQC.annulus (Real.exp (-(2 * Real.pi * w / ℓ))) 1) :
    stripCoord ℓ z ∈ flatStrip w := by
  have hz0 : 0 < ‖z‖ := (Real.exp_pos _).trans hz.1
  have hc : 0 < ℓ / (2 * Real.pi) := div_pos hℓ Real.two_pi_pos
  show 0 < (stripCoord ℓ z).im ∧ (stripCoord ℓ z).im < w
  rw [stripCoord_im]
  have h1 : Real.log ‖z‖ < 0 := Real.log_neg hz0 hz.2
  have h2 : -(2 * Real.pi * w / ℓ) < Real.log ‖z‖ := by
    rw [← Real.exp_lt_exp, Real.exp_log hz0]; exact hz.1
  constructor
  · nlinarith
  · have : -(ℓ / (2 * Real.pi)) * Real.log ‖z‖ < -(ℓ / (2 * Real.pi)) * -(2 * Real.pi * w / ℓ) :=
      mul_lt_mul_of_neg_left h2 (neg_neg_of_pos hc)
    calc _ < -(ℓ / (2 * Real.pi)) * -(2 * Real.pi * w / ℓ) := this
      _ = w := by field_simp

/-- Branches of `stripCoord` differ by integer multiples of `ℓ`. -/
theorem stripCoord_branch {ℓ : ℝ} (hℓ : 0 < ℓ) {u v : ℂ} (h : exp u = exp v) :
    ∃ n : ℤ, ℓ * u / (2 * Real.pi * I) = ℓ * v / (2 * Real.pi * I) + n * ℓ := by
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h
  refine ⟨n, ?_⟩
  rw [hn, mul_add, add_div]
  congr 1
  field_simp [two_pi_I_ne_zero]

variable {w ℓ : ℝ} {F : ℂ → X}

/-- **A flat cylinder as an embedded annulus.** -/
def ConfAnnulus.ofPeriodic (hw : 0 < w) (hℓ : 0 < ℓ)
    (hF : ∀ ζ ∈ flatStrip w, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F ζ)
    (hper : ∀ ζ ∈ flatStrip w, F (ζ + ℓ) = F ζ)
    (hinj : ∀ ζ ∈ flatStrip w, ∀ ζ' ∈ flatStrip w, F ζ = F ζ' → ∃ n : ℤ, ζ' = ζ + n * ℓ) :
    ConfAnnulus X where
  r₁ := Real.exp (-(2 * Real.pi * w / ℓ))
  r₂ := 1
  pos := Real.exp_pos _
  lt := Real.exp_lt_one_iff.2 (neg_neg_of_pos (div_pos (by positivity) hℓ))
  e := F ∘ stripCoord ℓ
  inj := fun z hz z' hz' h => by
    obtain ⟨n, hn⟩ := hinj _ (stripCoord_mem hℓ hz) _ (stripCoord_mem hℓ hz') h
    have hz0 : z ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans hz.1)
    have hz0' : z' ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans hz'.1)
    have hℓ0 : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ.ne'
    have hlog : log z' = log z + n * (2 * Real.pi * I) := by
      unfold stripCoord at hn
      field_simp [two_pi_I_ne_zero] at hn
      linear_combination hn
    rw [← exp_log hz0, ← exp_log hz0', hlog, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  holo := fun z₀ hz₀ => by
    have hAo := LiZhongQC.isOpen_annulus (Real.exp (-(2 * Real.pi * w / ℓ))) 1
    have hz0 : z₀ ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans hz₀.1)
    by_cases hs : z₀ ∈ slitPlane
    · exact (hF _ (stripCoord_mem hℓ hz₀)).comp z₀
        (((differentiableAt_const _).mul (differentiableAt_log hs)).div_const _).mdifferentiableAt
    · -- the branch `log(-z) + πi`
      have hns : -z₀ ∈ slitPlane := by
        rw [mem_slitPlane_iff] at hs ⊢
        push Not at hs
        rcases lt_or_eq_of_le hs.1 with h | h
        · left; simpa using h
        · exfalso; apply hz0
          apply Complex.ext
          · simpa using h
          · simpa using hs.2
      set g : ℂ → ℂ := fun z => ℓ * (log (-z) + Real.pi * I) / (2 * Real.pi * I) with hg
      have hgd : DifferentiableAt ℂ g z₀ :=
        ((differentiableAt_const _).mul
          (((differentiableAt_log hns).comp z₀ differentiableAt_id.neg).add_const _)).div_const _
      have hexp : ∀ z : ℂ, -z ∈ slitPlane → exp (log (-z) + Real.pi * I) = exp (log z) := by
        intro z hz
        have hz' : z ≠ 0 := fun h => by rw [h, neg_zero] at hz; exact slitPlane_ne_zero hz rfl
        rw [exp_add, exp_log (slitPlane_ne_zero hz), exp_log hz', exp_pi_mul_I]; ring
      obtain ⟨n₀, hn₀⟩ := stripCoord_branch hℓ (hexp z₀ hns)
      have hgS : g z₀ ∈ flatStrip w := by
        rw [show g z₀ = stripCoord ℓ z₀ + n₀ * ℓ from hn₀]
        simpa using flatStrip_add_real (stripCoord_mem hℓ hz₀) (n₀ * ℓ)
      refine ((hF _ hgS).comp z₀ hgd.mdifferentiableAt).congr_of_eventuallyEq ?_
      have hsl : ∀ᶠ z in 𝓝 z₀, -z ∈ slitPlane :=
        (continuous_neg.continuousAt (x := z₀)).preimage_mem_nhds (isOpen_slitPlane.mem_nhds hns)
      filter_upwards [hAo.mem_nhds hz₀, hsl] with z hz hzs
      obtain ⟨n, hn⟩ := stripCoord_branch hℓ (hexp z hzs)
      show F (stripCoord ℓ z) = F (g z)
      rw [show g z = stripCoord ℓ z + n * ℓ from hn,
        periodic_int_of_strip hper n _ (stripCoord_mem hℓ hz)]

variable (hw : 0 < w) (hℓ : 0 < ℓ) (hF : ∀ ζ ∈ flatStrip w, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F ζ)
  (hper : ∀ ζ ∈ flatStrip w, F (ζ + ℓ) = F ζ)
  (hinj : ∀ ζ ∈ flatStrip w, ∀ ζ' ∈ flatStrip w, F ζ = F ζ' → ∃ n : ℤ, ζ' = ζ + n * ℓ)

/-- **The modulus of a flat cylinder is height over circumference.** -/
theorem ConfAnnulus.mod_ofPeriodic :
    (ConfAnnulus.ofPeriodic hw hℓ hF hper hinj).mod = ENNReal.ofReal (w / ℓ) := by
  rw [ConfAnnulus.mod_eq]
  congr 1
  show Real.log (1 / Real.exp (-(2 * Real.pi * w / ℓ))) / (2 * Real.pi) = w / ℓ
  rw [one_div, Real.log_inv, Real.log_exp]
  field_simp

/-- Every point of the strip is `stripCoord` of a point of the annulus. -/
theorem exists_stripCoord_eq (hℓ : 0 < ℓ) {ζ : ℂ} (hζ : ζ ∈ flatStrip w) :
    ∃ z ∈ LiZhongQC.annulus (Real.exp (-(2 * Real.pi * w / ℓ))) 1,
      ∃ n : ℤ, ζ = stripCoord ℓ z + n * ℓ := by
  set z := exp (2 * Real.pi * I / ℓ * ζ) with hz
  have hℓ0 : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ.ne'
  have hnorm : ‖z‖ = Real.exp (-(2 * Real.pi / ℓ) * ζ.im) := by
    rw [hz, norm_exp]; congr 1
    rw [show (2 * Real.pi * I / ℓ : ℂ) = ((2 * Real.pi / ℓ : ℝ) : ℂ) * I by push_cast; ring,
      mul_assoc, re_ofReal_mul, I_mul_re]
    ring
  have hc : 0 < 2 * Real.pi / ℓ := div_pos Real.two_pi_pos hℓ
  refine ⟨z, ⟨?_, ?_⟩, ?_⟩
  · rw [hnorm, Real.exp_lt_exp]
    have := hζ.2
    have : (2 * Real.pi / ℓ) * ζ.im < (2 * Real.pi / ℓ) * w := mul_lt_mul_of_pos_left this hc
    have e : 2 * Real.pi * w / ℓ = 2 * Real.pi / ℓ * w := by ring
    rw [e]; linarith
  · rw [hnorm, Real.exp_lt_one_iff]
    have := mul_pos hc hζ.1
    linarith
  · have hzl : exp (log z) = exp (2 * Real.pi * I / ℓ * ζ) := by
      rw [exp_log (exp_ne_zero _)]
    obtain ⟨n, hn⟩ := stripCoord_branch hℓ hzl.symm
    refine ⟨n, ?_⟩
    unfold stripCoord
    rw [← hn]
    field_simp [two_pi_I_ne_zero]

/-- **The image of a flat cylinder annulus is the image of the strip.** -/
theorem ConfAnnulus.image_ofPeriodic :
    (ConfAnnulus.ofPeriodic hw hℓ hF hper hinj).image = F '' flatStrip w := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, stripCoord_mem hℓ hz, rfl⟩
  · rintro ⟨ζ, hζ, rfl⟩
    obtain ⟨z, hz, n, hn⟩ := exists_stripCoord_eq hℓ hζ
    refine ⟨z, hz, ?_⟩
    show F (stripCoord ℓ z) = F ζ
    rw [hn, periodic_int_of_strip hper n _ (stripCoord_mem hℓ hz)]

end Thurston
