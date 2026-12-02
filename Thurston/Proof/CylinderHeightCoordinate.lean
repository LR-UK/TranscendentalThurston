module

public import Thurston.Cylinder.CylinderData
public import Thurston.Modulus.AnnulusHolomorphicCoordinate
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

@[expose] public section

open Set Function Filter Topology Complex LiZhongQC
open scoped Manifold ContDiff

noncomputable section
namespace Thurston.FlatCylChart

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {q : X → ℂ → ℂ}
  (D : FlatCylChart q)

/-- The height coordinate of a flat cylinder descends from the imaginary
part of its strip parameter. -/
def height (x : X) : ℝ :=
  (stripCoord D.ℓ (invFunOn D.annulus.e D.annulus.dom x)).im

theorem height_eq_im_of_strip {z : ℂ} (hz : z ∈ flatStrip D.w) :
    D.height (D.F z) = z.im := by
  obtain ⟨v, hv, k, hZ⟩ := exists_stripCoord_eq D.hℓ hz
  have hv' : v ∈ D.annulus.dom := hv
  have hP : D.F z = D.annulus.e v := by
    have hGeo : stripCoord D.ℓ v ∈ flatStrip D.w := stripCoord_mem D.hℓ hv
    rw [hZ, periodic_int_of_strip D.per k _ hGeo]
    rfl
  unfold height
  have hInv : invFunOn D.annulus.e D.annulus.dom (D.annulus.e v) = v :=
    (show InjOn D.annulus.e D.annulus.dom from D.annulus.inj).leftInvOn_invFunOn hv'
  rw [hP, hInv, hZ]
  simp [Complex.add_im, Complex.mul_im]

theorem continuousOn_height : ContinuousOn D.height D.annulus.image := by
  let E := D.annulus
  let g := invFunOn E.e E.dom
  have hG : ContinuousOn g E.image :=
    continuousOn_invFunOn_of_injOn (isOpen_annulus _ _) E.continuousOn_e E.inj
  have hLog : ContinuousOn (fun z : ℂ => Real.log ‖z‖) E.dom := by
    apply continuous_norm.continuousOn.log
    intro z hz
    exact (E.pos.trans hz.1).ne'
  have hComp := hLog.comp hG (fun _ hx => invFunOn_mem hx)
  change ContinuousOn (fun x => (stripCoord D.ℓ (g x)).im) E.image
  simp_rw [stripCoord_im]
  exact hComp.const_mul _

/-- The level at an interior height is the image of the corresponding
horizontal line of the strip. -/
theorem height_level_image (t : ℝ) (ht : t ∈ Ioo 0 D.w) :
    {x ∈ D.annulus.image | D.height x = t} = D.F '' {z : ℂ | z.im = t} := by
  ext x
  constructor
  · rintro ⟨hx, h⟩
    rw [D.image_annulus] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    exact ⟨z, (D.height_eq_im_of_strip hz).symm.trans h, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    change z.im = t at hz
    have hS : z ∈ flatStrip D.w := by change z.im ∈ Ioo 0 D.w; rwa [hz]
    refine ⟨?_, (D.height_eq_im_of_strip hS).trans hz⟩
    rw [D.image_annulus]
    exact mem_image_of_mem _ hS

/-- Closed height bands contained in a cylinder have compact images. -/
theorem isCompact_height_band {u v : ℝ} (hu : 0 < u) (hv : v < D.w) :
    IsCompact {x ∈ D.annulus.image | D.height x ∈ Icc u v} := by
  let f (p : ℝ × ℝ) : ℂ := p.1 + p.2 * Complex.I
  let K := Icc (0 : ℝ) D.ℓ ×ˢ Icc u v
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hf : Continuous f := by fun_prop
  have hS : f '' K ⊆ flatStrip D.w := by
    rintro _ ⟨p, hp, rfl⟩
    change (f p).im ∈ Ioo 0 D.w
    have hm : (f p).im = p.2 := by simp [f]
    rw [hm]
    exact ⟨hu.trans_le hp.2.1, hp.2.2.trans_lt hv⟩
  have hComp := (hK.image hf).image_of_continuousOn
    (fun z hz => (D.vert z (hS hz)).1.continuousWithinAt)
  have hEq : D.F '' f '' K = {x ∈ D.annulus.image | D.height x ∈ Icc u v} := by
    ext x
    constructor
    · rintro ⟨z, ⟨p, hp, rfl⟩, rfl⟩
      have hF := hS ⟨p, hp, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [D.image_annulus]
        exact mem_image_of_mem _ hF
      · rw [D.height_eq_im_of_strip hF, show (f p).im = p.2 by simp [f]]
        exact hp.2
    · rintro ⟨hx, hHeight⟩
      rw [D.image_annulus] at hx
      obtain ⟨z, hz, rfl⟩ := hx
      rw [D.height_eq_im_of_strip hz] at hHeight
      let k := ⌊z.re / D.ℓ⌋
      let p : ℝ × ℝ := (z.re - (k : ℝ) * D.ℓ, z.im)
      have hLo : 0 ≤ p.1 := sub_nonneg.2 ((le_div_iff₀ D.hℓ).1 (Int.floor_le _))
      have hHi : p.1 ≤ D.ℓ := by
        have hh := (div_lt_iff₀ D.hℓ).1 (Int.lt_floor_add_one (z.re / D.ℓ))
        change z.re - (k : ℝ) * D.ℓ ≤ D.ℓ
        nlinarith
      have hp : p ∈ K := ⟨⟨hLo, hHi⟩, hHeight⟩
      have hE : f p + (k : ℂ) * D.ℓ = z := by
        apply Complex.ext <;> simp [f, p, Complex.mul_re, Complex.mul_im]
      exact ⟨f p, ⟨p, hp, rfl⟩,
        (periodic_int_of_strip D.per k _ (hS ⟨p, hp, rfl⟩)).symm.trans (congrArg D.F hE)⟩
  exact hEq ▸ hComp

/-- The round annulus radius corresponding to a flat height. -/
def heightRadius (t : ℝ) : ℝ :=
  Real.exp (-(2 * Real.pi * t / D.ℓ))

theorem heightRadius_mem {t : ℝ} (ht : t ∈ Ioo 0 D.w) :
    D.heightRadius t ∈ Ioo D.annulus.r₁ D.annulus.r₂ := by
  change Real.exp (-(2 * Real.pi * D.w / D.ℓ)) <
      Real.exp (-(2 * Real.pi * t / D.ℓ)) ∧ Real.exp (-(2 * Real.pi * t / D.ℓ)) < 1
  have h₁ := div_lt_div_of_pos_right (mul_lt_mul_of_pos_left ht.2 Real.two_pi_pos) D.hℓ
  exact ⟨Real.exp_lt_exp.2 (neg_lt_neg h₁),
    Real.exp_lt_one_iff.2 (neg_lt_zero.2 (div_pos (mul_pos Real.two_pi_pos ht.1) D.hℓ))⟩

/-- The simple core at the indicated height, with its periodic strip
parameter. -/
def levelCore (t : ℝ) (ht : t ∈ Ioo 0 D.w) : C(Circle, X) :=
  D.annulus.radialLoop (D.heightRadius t) (D.heightRadius_mem ht)

theorem levelCore_apply_exp {t : ℝ} (ht : t ∈ Ioo 0 D.w) (s : ℝ) :
    D.levelCore t ht (Circle.exp (2 * Real.pi * s)) =
      D.F (((D.ℓ : ℂ) * (s : ℂ)) + (t : ℂ) * Complex.I) := by
  let L : ℂ := ((-(2 * Real.pi * t / D.ℓ) : ℝ) : ℂ) +
    ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I
  have hZ : Complex.exp L =
      (D.heightRadius t : ℂ) * (Circle.exp (2 * Real.pi * s) : ℂ) := by
    simp only [L, Complex.exp_add, ← Complex.ofReal_exp, heightRadius, Circle.coe_exp]
  have hExp : Complex.exp L ∈ D.annulus.dom := by
    rw [hZ]
    exact D.annulus.mem_dom_of_norm (D.heightRadius_mem ht) _
  have hRead := (D.strip_of_log L hExp).2
  have hCoord : (D.ℓ : ℂ) * L / (2 * Real.pi * Complex.I) =
      ((D.ℓ : ℂ) * (s : ℂ)) + (t : ℂ) * Complex.I := by
    have hℓ : (D.ℓ : ℂ) ≠ 0 := by exact_mod_cast D.hℓ.ne'
    rw [div_eq_iff two_pi_I_ne_zero]
    dsimp only [L]
    push_cast
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hCoord, hZ] at hRead
  exact hRead.symm

theorem levelCore_injective {t : ℝ} (ht : t ∈ Ioo 0 D.w) :
    Injective (D.levelCore t ht) := by
  intro u v h
  have hR := D.heightRadius_mem ht
  have hu := D.annulus.mem_dom_of_norm hR u
  have hv := D.annulus.mem_dom_of_norm hR v
  have hEq := D.annulus.inj hu hv h
  apply Subtype.ext
  exact mul_left_cancel₀ (by exact_mod_cast (Real.exp_pos (-(2 * Real.pi * t / D.ℓ))).ne') hEq

theorem range_levelCore {t : ℝ} (ht : t ∈ Ioo 0 D.w) :
    range (D.levelCore t ht) = {x ∈ D.annulus.image | D.height x = t} := by
  rw [D.height_level_image t ht]
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    let s := θ / (2 * Real.pi)
    have hs : 2 * Real.pi * s = θ := by
      dsimp only [s]
      field_simp
    rw [← hs, D.levelCore_apply_exp ht s]
    exact ⟨_, by simp [Complex.add_im, Complex.mul_im], rfl⟩
  · rintro ⟨z, hz, rfl⟩
    let s := z.re / D.ℓ
    refine ⟨Circle.exp (2 * Real.pi * s), ?_⟩
    rw [D.levelCore_apply_exp ht s]
    apply congrArg D.F
    apply Complex.ext
    · simp [Complex.add_re, Complex.mul_re, s]
      field_simp [D.hℓ.ne']
    · simpa [Complex.add_im, Complex.mul_im] using hz.symm

end Thurston.FlatCylChart

