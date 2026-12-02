module

public import Thurston.Cylinder.FlatCylinder

@[expose] public section

/-! # Stretched flat cylinders on the ray (Stage 5, option (c))

On the Teichmüller ray the natural parameter of a vertical cylinder is stretched by
`x + iy ↦ e^t x + i e^{-t} y` (Li–Zhong's `e^{2t}x + iy`, rescaled by `e^{-t}`). In the rotated
cylinder coordinate `u = a + ib` (period along the real axis, height along the imaginary axis) the
inverse stretch is `unstretch t (a + ib) = e^t a + i e^{-t} b`.

Let `F` be a flat cylinder on `Y₀` (height `w`, circumference `ℓ`) and `φ : Y₀ → Y₁` an injective
marking map. **Option (c) hypothesis:** `φ ∘ F ∘ unstretch t` is holomorphic on the stretched strip
`0 < Im u < e^t w`.

* `ConfAnnulus.stretch`: the stretched cylinder is an embedded annulus of `Y₁`.
* `mod_stretch`: its modulus is `e^{2t} · w/ℓ`.
* `image_stretch`: its image is `φ(F(strip))`.
* `stretch_hasCore`: its core is in the class of `φ ∘ β` whenever the original cylinder has core
  class `β`. The radial loop of radius `ρ'` is `φ` of the radial loop of radius
  `ρ = exp(e^{-2t} log ρ')` of the original cylinder.
-/

open Set Filter Topology Complex
open scoped Manifold ENNReal

noncomputable section

namespace Thurston

/-- The inverse stretch `e^t a + i e^{-t} b` in the rotated cylinder coordinate. -/
def unstretch (t : ℝ) (ζ : ℂ) : ℂ := ⟨Real.exp t * ζ.re, Real.exp (-t) * ζ.im⟩

@[simp] theorem unstretch_re (t : ℝ) (ζ : ℂ) : (unstretch t ζ).re = Real.exp t * ζ.re := rfl
@[simp] theorem unstretch_im (t : ℝ) (ζ : ℂ) : (unstretch t ζ).im = Real.exp (-t) * ζ.im := rfl

theorem exp_mul_exp_neg (t : ℝ) : Real.exp t * Real.exp (-t) = 1 := by
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

theorem unstretch_mem {w t : ℝ} {ζ : ℂ} (h : ζ ∈ flatStrip (Real.exp t * w)) :
    unstretch t ζ ∈ flatStrip w := by
  obtain ⟨h1, h2⟩ := h
  have he := Real.exp_pos (-t)
  refine ⟨by simp only [unstretch_im]; positivity, ?_⟩
  simp only [unstretch_im]
  calc Real.exp (-t) * ζ.im < Real.exp (-t) * (Real.exp t * w) := mul_lt_mul_of_pos_left h2 he
    _ = w := by rw [← mul_assoc, mul_comm (Real.exp (-t)), exp_mul_exp_neg, one_mul]

theorem unstretch_add (t ℓ : ℝ) (ζ : ℂ) :
    unstretch t (ζ + ((Real.exp (-t) * ℓ : ℝ) : ℂ)) = unstretch t ζ + ℓ := by
  apply Complex.ext
  · simp only [unstretch_re, add_re, ofReal_re]
    rw [mul_add, ← mul_assoc, exp_mul_exp_neg, one_mul]
  · simp only [unstretch_im, add_im, ofReal_im, add_zero]

theorem exists_unstretch_eq {w t : ℝ} {ζ : ℂ} (h : ζ ∈ flatStrip w) :
    ∃ u ∈ flatStrip (Real.exp t * w), unstretch t u = ζ := by
  refine ⟨⟨Real.exp (-t) * ζ.re, Real.exp t * ζ.im⟩, ⟨?_, ?_⟩, ?_⟩
  · show 0 < Real.exp t * ζ.im; exact mul_pos (Real.exp_pos t) h.1
  · show Real.exp t * ζ.im < Real.exp t * w; exact mul_lt_mul_of_pos_left h.2 (Real.exp_pos t)
  · apply Complex.ext
    · show Real.exp t * (Real.exp (-t) * ζ.re) = ζ.re
      rw [← mul_assoc, exp_mul_exp_neg, one_mul]
    · show Real.exp (-t) * (Real.exp t * ζ.im) = ζ.im
      rw [← mul_assoc, mul_comm (Real.exp (-t)), exp_mul_exp_neg, one_mul]

/-- The real part of the strip coordinate: `(ℓ/2π) arg z`. -/
theorem stripCoord_re (ℓ : ℝ) (z : ℂ) :
    (stripCoord ℓ z).re = ℓ / (2 * Real.pi) * arg z := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have e : stripCoord ℓ z = -(I * (((ℓ / (2 * Real.pi) : ℝ) : ℂ) * log z)) := by
    unfold stripCoord
    rw [div_eq_iff two_pi_I_ne_zero]
    push_cast
    field_simp
    ring_nf
    rw [I_sq]; ring
  rw [e, neg_re, mul_re, I_re, I_im, zero_mul, one_mul, zero_sub, neg_neg, im_ofReal_mul, log_im]

variable {Y₀ Y₁ : Type*} [TopologicalSpace Y₀] [ChartedSpace ℂ Y₀] [TopologicalSpace Y₁]
  [ChartedSpace ℂ Y₁] {w ℓ : ℝ} {F : ℂ → Y₀}

theorem stretch_periodic (hper : ∀ ζ ∈ flatStrip w, F (ζ + ℓ) = F ζ) (φ : Y₀ → Y₁) (t : ℝ) :
    ∀ ζ ∈ flatStrip (Real.exp t * w), (φ ∘ F ∘ unstretch t) (ζ + ((Real.exp (-t) * ℓ : ℝ) : ℂ)) =
      (φ ∘ F ∘ unstretch t) ζ := fun ζ hζ => by
  simp only [Function.comp_apply]
  rw [unstretch_add, hper _ (unstretch_mem hζ)]

theorem stretch_inj (hinj : ∀ ζ ∈ flatStrip w, ∀ ζ' ∈ flatStrip w, F ζ = F ζ' →
      ∃ n : ℤ, ζ' = ζ + n * ℓ) {φ : Y₀ → Y₁} (hφ : Function.Injective φ) (t : ℝ) :
    ∀ ζ ∈ flatStrip (Real.exp t * w), ∀ ζ' ∈ flatStrip (Real.exp t * w),
      (φ ∘ F ∘ unstretch t) ζ = (φ ∘ F ∘ unstretch t) ζ' →
        ∃ n : ℤ, ζ' = ζ + n * ((Real.exp (-t) * ℓ : ℝ) : ℂ) := by
  intro ζ hζ ζ' hζ' h
  obtain ⟨n, hn⟩ := hinj _ (unstretch_mem hζ) _ (unstretch_mem hζ') (hφ h)
  refine ⟨n, ?_⟩
  have h1 := congrArg Complex.re hn
  have h2 := congrArg Complex.im hn
  simp only [unstretch_re, unstretch_im, add_re, add_im, mul_re, mul_im, intCast_re, intCast_im,
    ofReal_re, ofReal_im, mul_zero, zero_mul, sub_zero, add_zero] at h1 h2
  have he := Real.exp_pos t
  have he' := Real.exp_pos (-t)
  apply Complex.ext
  · simp only [add_re, mul_re, intCast_re, intCast_im, ofReal_re, ofReal_im, mul_zero, sub_zero]
    have : ζ'.re = Real.exp (-t) * (Real.exp t * ζ.re + n * ℓ) := by
      rw [← h1, ← mul_assoc, mul_comm (Real.exp (-t)), exp_mul_exp_neg, one_mul]
    rw [this, mul_add, ← mul_assoc, mul_comm (Real.exp (-t)), exp_mul_exp_neg, one_mul]
    ring
  · simp only [add_im, mul_im, intCast_re, intCast_im, ofReal_re, ofReal_im, mul_zero, zero_mul,
      add_zero]
    exact (mul_left_cancel₀ he'.ne' h2)

variable (hw : 0 < w) (hℓ : 0 < ℓ) (hper : ∀ ζ ∈ flatStrip w, F (ζ + ℓ) = F ζ)
  (hinj : ∀ ζ ∈ flatStrip w, ∀ ζ' ∈ flatStrip w, F ζ = F ζ' → ∃ n : ℤ, ζ' = ζ + n * ℓ)
  (φ : C(Y₀, Y₁)) (hφ : Function.Injective φ) (t : ℝ)
  (hG : ∀ ζ ∈ flatStrip (Real.exp t * w), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (φ ∘ F ∘ unstretch t) ζ)

/-- **The stretched cylinder** as an embedded annulus of `Y₁`. -/
def ConfAnnulus.stretch : ConfAnnulus Y₁ :=
  ConfAnnulus.ofPeriodic (w := Real.exp t * w) (ℓ := Real.exp (-t) * ℓ)
    (mul_pos (Real.exp_pos t) hw) (mul_pos (Real.exp_pos (-t)) hℓ) hG
    (stretch_periodic hper φ t) (stretch_inj hinj hφ t)

/-- **The stretched cylinder has modulus `e^{2t} w/ℓ`.** -/
theorem ConfAnnulus.mod_stretch :
    (ConfAnnulus.stretch hw hℓ hper hinj φ hφ t hG).mod =
      ENNReal.ofReal (Real.exp (2 * t)) * ENNReal.ofReal (w / ℓ) := by
  rw [ConfAnnulus.stretch, ConfAnnulus.mod_ofPeriodic, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  have he := Real.exp_pos (-t)
  rw [show 2 * t = t - (-t) by ring, Real.exp_sub]
  field_simp

theorem ConfAnnulus.image_stretch :
    (ConfAnnulus.stretch hw hℓ hper hinj φ hφ t hG).image = φ '' (F '' flatStrip w) := by
  rw [ConfAnnulus.stretch, ConfAnnulus.image_ofPeriodic, image_comp, image_comp]
  congr 2
  ext ζ
  constructor
  · rintro ⟨u, hu, rfl⟩; exact unstretch_mem hu
  · intro hζ; exact exists_unstretch_eq hζ

/-- The radius `exp(e^{-2t} log ρ')` lies in the original annulus. -/
theorem stretch_radius_mem {ρ' : ℝ}
    (hρ' : Real.exp (-(2 * Real.pi * (Real.exp t * w) / (Real.exp (-t) * ℓ))) < ρ' ∧ ρ' < 1) :
    Real.exp (-(2 * Real.pi * w / ℓ)) < Real.exp (Real.exp (-(2 * t)) * Real.log ρ') ∧
      Real.exp (Real.exp (-(2 * t)) * Real.log ρ') < 1 := by
  have hρ0 : 0 < ρ' := (Real.exp_pos _).trans hρ'.1
  have hL0 : Real.log ρ' < 0 := Real.log_neg hρ0 hρ'.2
  have hL1 := (Real.lt_log_iff_exp_lt hρ0).2 hρ'.1
  have hc := Real.exp_pos (-(2 * t))
  have key : Real.exp (-(2 * t)) * (2 * Real.pi * (Real.exp t * w) / (Real.exp (-t) * ℓ)) =
      2 * Real.pi * w / ℓ := by
    rw [Real.exp_neg, Real.exp_neg, show 2 * t = t + t by ring, Real.exp_add]
    have := Real.exp_pos t
    field_simp
  constructor
  · rw [Real.exp_lt_exp]
    have := mul_lt_mul_of_pos_left hL1 hc
    rw [mul_neg, key] at this
    exact this
  · rw [Real.exp_lt_one_iff]
    exact mul_neg_of_pos_of_neg hc hL0

variable (hF : ∀ ζ ∈ flatStrip w, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F ζ)

/-- Radial loops of the stretched cylinder are `φ` of radial loops of the original one. -/
theorem stretch_radialLoop_apply {ρ' ρ : ℝ}
    (hρ' : (ConfAnnulus.stretch hw hℓ hper hinj φ hφ t hG).r₁ < ρ' ∧
      ρ' < (ConfAnnulus.stretch hw hℓ hper hinj φ hφ t hG).r₂)
    (hρ : (ConfAnnulus.ofPeriodic hw hℓ hF hper hinj).r₁ < ρ ∧
      ρ < (ConfAnnulus.ofPeriodic hw hℓ hF hper hinj).r₂)
    (hρdef : ρ = Real.exp (Real.exp (-(2 * t)) * Real.log ρ')) (θ : Circle) :
    (ConfAnnulus.stretch hw hℓ hper hinj φ hφ t hG).radialLoop ρ' hρ' θ =
      φ ((ConfAnnulus.ofPeriodic hw hℓ hF hper hinj).radialLoop ρ hρ θ) := by
  have hρ'0 : 0 < ρ' := (ConfAnnulus.stretch hw hℓ hper hinj φ hφ t hG).pos.trans hρ'.1
  have hρ0 : 0 < ρ := (ConfAnnulus.ofPeriodic hw hℓ hF hper hinj).pos.trans hρ.1
  show φ (F (unstretch t (stripCoord (Real.exp (-t) * ℓ) ((ρ' : ℂ) * θ)))) =
    φ (F (stripCoord ℓ ((ρ : ℂ) * θ)))
  congr 2
  have he := Real.exp_pos t
  apply Complex.ext
  · rw [unstretch_re, stripCoord_re, stripCoord_re, arg_real_mul _ hρ'0, arg_real_mul _ hρ0,
      Real.exp_neg]
    field_simp
  · rw [unstretch_im, stripCoord_im, stripCoord_im, norm_mul, norm_mul, norm_real, norm_real,
      Circle.norm_coe, mul_one, mul_one, Real.norm_of_nonneg hρ'0.le,
      Real.norm_of_nonneg hρ0.le, hρdef, Real.log_exp, Real.exp_neg, Real.exp_neg,
      show 2 * t = t + t by ring, Real.exp_add]
    field_simp

/-- **The stretched cylinder lies in the pushed-forward class.** -/
theorem ConfAnnulus.stretch_hasCore {β : C(Circle, Y₀)}
    (h : (ConfAnnulus.ofPeriodic hw hℓ hF hper hinj).HasCore β) :
    (ConfAnnulus.stretch hw hℓ hper hinj φ hφ t hG).HasCore (φ.comp β) := by
  set C₀ := ConfAnnulus.ofPeriodic hw hℓ hF hper hinj with hC₀
  set Ct := ConfAnnulus.stretch hw hℓ hper hinj φ hφ t hG with hCt
  have hρ' := Ct.coreRadius_mem
  have hρ : C₀.r₁ < Real.exp (Real.exp (-(2 * t)) * Real.log Ct.coreRadius) ∧
      Real.exp (Real.exp (-(2 * t)) * Real.log Ct.coreRadius) < C₀.r₂ :=
    stretch_radius_mem t hρ'
  have hloop : Ct.core = φ.comp (C₀.radialLoop _ hρ) := by
    ext θ
    exact stretch_radialLoop_apply hw hℓ hper hinj φ hφ t hG hF hρ' hρ rfl θ
  have hh : Ct.core.Homotopic (φ.comp C₀.core) := by
    rw [hloop]
    exact (ContinuousMap.Homotopic.refl φ).comp (C₀.radialLoop_homotopic hρ C₀.coreRadius_mem)
  rcases h with h | h
  · exact Or.inl (hh.trans ((ContinuousMap.Homotopic.refl φ).comp h))
  · exact Or.inr (hh.trans ((ContinuousMap.Homotopic.refl φ).comp h))

end Thurston
