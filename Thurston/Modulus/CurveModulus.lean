module

public import Thurston.Modulus.PlanarSerial
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Analysis.Complex.Circle

@[expose] public section

/-! # Embedded annuli and the modulus of a curve class on a Riemann surface (model (A))

Maintainer decision (2026-11-26): `Mod_X(β)` is the supremum of the moduli of embedded annuli with
core class `β`, and the modulus is height over circumference.

* `ConfAnnulus X`: a conformal (round) annulus in `X`, i.e. a map `e : ℂ → X` that is holomorphic
  and injective on `{r₁ < |z| < r₂}`. Its modulus is `log (r₂/r₁) / (2π)`. Every non-degenerate
  doubly connected planar domain is conformally round (Li–Zhong Theorem 2.1), so no generality is
  lost.
* `ConfAnnulus.core`: the core loop `t ↦ e(ρ t)` on the unit circle `t ∈ Circle`, `ρ` the middle
  radius. `radialLoop_homotopic`: all the circles `|z| = ρ`, `r₁ < ρ < r₂`, give freely homotopic
  loops.
* `HasCore A γ`: the core of `A` is freely homotopic to `γ` or to its reverse. Curve classes are
  unoriented.
* `curveMod γ = Mod_X(γ) = ⨆_{A : HasCore A γ} mod A`. It depends only on the unoriented free
  homotopy class (`curveMod_congr`, `curveMod_reverse`). Holomorphic injections do not decrease it
  (`curveMod_le_comp`), so it is a biholomorphic invariant (`curveMod_comp_eq`).
* `ConfAnnulus.restrict`, `mod_restrict_le`: a round sub-annulus has the same core class and
  smaller modulus.
-/

open Set LiZhongQC
open scoped Manifold ENNReal Real unitInterval

noncomputable section

namespace Thurston

/-- A conformal round annulus in a Riemann surface `X`: `e` is holomorphic and injective on
`{r₁ < |z| < r₂}`. -/
structure ConfAnnulus (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] where
  r₁ : ℝ
  r₂ : ℝ
  pos : 0 < r₁
  lt : r₁ < r₂
  e : ℂ → X
  inj : InjOn e (annulus r₁ r₂)
  holo : ∀ z ∈ annulus r₁ r₂, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e z

theorem annulus_subset_annulus {r₁ r₂ s₁ s₂ : ℝ} (h₁ : r₁ ≤ s₁) (h₂ : s₂ ≤ r₂) :
    annulus s₁ s₂ ⊆ annulus r₁ r₂ := fun _ hz =>
  ⟨lt_of_le_of_lt h₁ hz.1, lt_of_lt_of_le hz.2 h₂⟩

/-- Reversal of a free loop. -/
def reverseLoop {X : Type*} [TopologicalSpace X] (γ : C(Circle, X)) : C(Circle, X) :=
  γ.comp ⟨fun t => t⁻¹, continuous_inv⟩

@[simp] theorem reverseLoop_reverseLoop {X : Type*} [TopologicalSpace X] (γ : C(Circle, X)) :
    reverseLoop (reverseLoop γ) = γ := by
  ext t; simp [reverseLoop]

theorem homotopic_reverseLoop {X : Type*} [TopologicalSpace X]
    {γ γ' : C(Circle, X)} (h : γ.Homotopic γ') :
    (reverseLoop γ).Homotopic (reverseLoop γ') :=
  h.comp (ContinuousMap.Homotopic.refl _)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

namespace ConfAnnulus

variable (A : ConfAnnulus X)

/-- The planar domain `{r₁ < |z| < r₂}`. -/
def dom : Set ℂ := annulus A.r₁ A.r₂

/-- The modulus (height over circumference). -/
def mod : ℝ≥0∞ := confMod A.dom

theorem mod_eq : A.mod = ENNReal.ofReal (Real.log (A.r₂ / A.r₁) / (2 * π)) :=
  confMod_annulus A.pos A.lt

theorem continuousOn_e : ContinuousOn A.e A.dom := fun z hz =>
  (A.holo z hz).continuousAt.continuousWithinAt

theorem mem_dom_of_norm {ρ : ℝ} (hρ : A.r₁ < ρ ∧ ρ < A.r₂) (t : Circle) :
    (ρ : ℂ) * (t : ℂ) ∈ A.dom := by
  have h0 : 0 ≤ ρ := by linarith [A.pos, hρ.1]
  show A.r₁ < ‖(ρ : ℂ) * (t : ℂ)‖ ∧ ‖(ρ : ℂ) * (t : ℂ)‖ < A.r₂
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg h0]
  exact hρ

theorem continuous_circle_coe : Continuous (fun t : Circle => (t : ℂ)) := continuous_subtype_val

/-- The loop `t ↦ e(ρ t)`. -/
def radialLoop (ρ : ℝ) (hρ : A.r₁ < ρ ∧ ρ < A.r₂) : C(Circle, X) where
  toFun t := A.e ((ρ : ℂ) * (t : ℂ))
  continuous_toFun := A.continuousOn_e.comp_continuous
    (continuous_const.mul continuous_circle_coe) (A.mem_dom_of_norm hρ)

/-- All the radial loops of an annulus are freely homotopic. -/
theorem radialLoop_homotopic {ρ ρ' : ℝ} (hρ : A.r₁ < ρ ∧ ρ < A.r₂)
    (hρ' : A.r₁ < ρ' ∧ ρ' < A.r₂) : (A.radialLoop ρ hρ).Homotopic (A.radialLoop ρ' hρ') := by
  have hr : ∀ s : I, A.r₁ < (1 - (s : ℝ)) * ρ + (s : ℝ) * ρ' ∧
      (1 - (s : ℝ)) * ρ + (s : ℝ) * ρ' < A.r₂ := fun s => by
    have h0 := unitInterval.nonneg s
    have h1 : 0 ≤ 1 - (s : ℝ) := sub_nonneg.2 (unitInterval.le_one s)
    set a := min (ρ - A.r₁) (ρ' - A.r₁)
    set b := min (A.r₂ - ρ) (A.r₂ - ρ')
    have ha : 0 < a := lt_min (by linarith [hρ.1]) (by linarith [hρ'.1])
    have hb : 0 < b := lt_min (by linarith [hρ.2]) (by linarith [hρ'.2])
    have e1 := mul_le_mul_of_nonneg_left (min_le_left (ρ - A.r₁) (ρ' - A.r₁)) h1
    have e2 := mul_le_mul_of_nonneg_left (min_le_right (ρ - A.r₁) (ρ' - A.r₁)) h0
    have e3 := mul_le_mul_of_nonneg_left (min_le_left (A.r₂ - ρ) (A.r₂ - ρ')) h1
    have e4 := mul_le_mul_of_nonneg_left (min_le_right (A.r₂ - ρ) (A.r₂ - ρ')) h0
    constructor <;> nlinarith
  have hc : Continuous fun p : I × Circle =>
      (((1 - (p.1 : ℝ)) * ρ + (p.1 : ℝ) * ρ' : ℝ) : ℂ) * (p.2 : ℂ) := by
    refine (Complex.continuous_ofReal.comp ?_).mul (continuous_circle_coe.comp continuous_snd)
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      continuous_const).add ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
  exact ⟨{ toFun := fun p => A.e ((((1 - (p.1 : ℝ)) * ρ + (p.1 : ℝ) * ρ' : ℝ) : ℂ) * (p.2 : ℂ))
           continuous_toFun := A.continuousOn_e.comp_continuous hc fun p =>
             A.mem_dom_of_norm (hr p.1) p.2
           map_zero_left := fun t => by simp [radialLoop]
           map_one_left := fun t => by simp [radialLoop] }⟩

/-- The middle radius. -/
def coreRadius : ℝ := (A.r₁ + A.r₂) / 2

theorem coreRadius_mem : A.r₁ < A.coreRadius ∧ A.coreRadius < A.r₂ := by
  unfold coreRadius; constructor <;> linarith [A.lt]

/-- The core loop. -/
def core : C(Circle, X) := A.radialLoop A.coreRadius A.coreRadius_mem

/-- The core of `A` lies in the unoriented free homotopy class of `γ`. -/
def HasCore (γ : C(Circle, X)) : Prop :=
  A.core.Homotopic γ ∨ A.core.Homotopic (reverseLoop γ)

theorem hasCore_congr {γ γ' : C(Circle, X)} (h : γ.Homotopic γ') :
    A.HasCore γ ↔ A.HasCore γ' := by
  constructor
  · rintro (h' | h')
    · exact Or.inl (h'.trans h)
    · exact Or.inr (h'.trans (homotopic_reverseLoop h))
  · rintro (h' | h')
    · exact Or.inl (h'.trans h.symm)
    · exact Or.inr (h'.trans (homotopic_reverseLoop h.symm))

theorem hasCore_reverseLoop {γ : C(Circle, X)} : A.HasCore (reverseLoop γ) ↔ A.HasCore γ := by
  unfold HasCore; rw [reverseLoop_reverseLoop, or_comm]

/-- A round sub-annulus `{s₁ < |z| < s₂}`. -/
def restrict (s₁ s₂ : ℝ) (h₁ : A.r₁ ≤ s₁) (h : s₁ < s₂) (h₂ : s₂ ≤ A.r₂) : ConfAnnulus X where
  r₁ := s₁
  r₂ := s₂
  pos := lt_of_lt_of_le A.pos h₁
  lt := h
  e := A.e
  inj := A.inj.mono (annulus_subset_annulus h₁ h₂)
  holo := fun z hz => A.holo z (annulus_subset_annulus h₁ h₂ hz)

theorem restrict_hasCore_iff {s₁ s₂ : ℝ} (h₁ : A.r₁ ≤ s₁) (h : s₁ < s₂) (h₂ : s₂ ≤ A.r₂)
    {γ : C(Circle, X)} : (A.restrict s₁ s₂ h₁ h h₂).HasCore γ ↔ A.HasCore γ := by
  set B := A.restrict s₁ s₂ h₁ h h₂
  have hm : A.r₁ < B.coreRadius ∧ B.coreRadius < A.r₂ :=
    ⟨lt_of_le_of_lt h₁ B.coreRadius_mem.1, lt_of_lt_of_le B.coreRadius_mem.2 h₂⟩
  have hBA : B.core.Homotopic A.core := by
    have : B.core = A.radialLoop B.coreRadius hm := rfl
    rw [this]; exact A.radialLoop_homotopic hm A.coreRadius_mem
  constructor
  · rintro (h' | h')
    · exact Or.inl (hBA.symm.trans h')
    · exact Or.inr (hBA.symm.trans h')
  · rintro (h' | h')
    · exact Or.inl (hBA.trans h')
    · exact Or.inr (hBA.trans h')

theorem mod_restrict_le {s₁ s₂ : ℝ} (h₁ : A.r₁ ≤ s₁) (h : s₁ < s₂) (h₂ : s₂ ≤ A.r₂) :
    (A.restrict s₁ s₂ h₁ h h₂).mod ≤ A.mod := by
  rw [mod_eq, mod_eq]
  refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ Real.two_pi_pos.le)
  have hs : 0 < s₁ := lt_of_lt_of_le A.pos h₁
  exact Real.log_le_log (div_pos (hs.trans h) hs) (div_le_div₀ (A.pos.trans A.lt).le h₂ A.pos h₁)

/-- Push an annulus forward by a holomorphic injection. -/
def map {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] (F : X → Y)
    (hF : ∀ x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F x) (hinj : Function.Injective F) :
    ConfAnnulus Y where
  r₁ := A.r₁
  r₂ := A.r₂
  pos := A.pos
  lt := A.lt
  e := F ∘ A.e
  inj := hinj.comp_injOn A.inj
  holo := fun z hz => (hF (A.e z)).comp z (A.holo z hz)

@[simp] theorem mod_map {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] (F : X → Y)
    (hF : ∀ x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F x) (hinj : Function.Injective F) :
    (A.map F hF hinj).mod = A.mod := rfl

end ConfAnnulus

/-- **The modulus of a curve class**: `Mod_X(γ) = sup { mod A : A has core class γ }`. -/
def curveMod (γ : C(Circle, X)) : ℝ≥0∞ := ⨆ (A : ConfAnnulus X) (_ : A.HasCore γ), A.mod

theorem ConfAnnulus.mod_le_curveMod (A : ConfAnnulus X) {γ : C(Circle, X)} (h : A.HasCore γ) :
    A.mod ≤ curveMod γ :=
  le_iSup₂ (f := fun (A : ConfAnnulus X) (_ : A.HasCore γ) => A.mod) A h

theorem curveMod_congr {γ γ' : C(Circle, X)} (h : γ.Homotopic γ') : curveMod γ = curveMod γ' := by
  unfold curveMod
  congr 1; ext A; exact iSup_congr_Prop (A.hasCore_congr h) fun _ => rfl

theorem curveMod_reverse (γ : C(Circle, X)) : curveMod (reverseLoop γ) = curveMod γ := by
  unfold curveMod
  congr 1; ext A; exact iSup_congr_Prop A.hasCore_reverseLoop fun _ => rfl

/-- Holomorphic injections do not decrease the modulus of a curve class. In particular
`Mod_U(γ) ≤ Mod_X(γ)` for an open subsurface `U ⊆ X`. -/
theorem curveMod_le_comp {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] (F : C(X, Y))
    (hF : ∀ x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F x) (hinj : Function.Injective F)
    (γ : C(Circle, X)) : curveMod γ ≤ curveMod (F.comp γ) := by
  refine iSup₂_le fun A hA => ?_
  rw [← A.mod_map F hF hinj]
  refine (A.map F hF hinj).mod_le_curveMod ?_
  have hcore : (A.map F hF hinj).core = F.comp A.core := rfl
  have hrev : reverseLoop (F.comp γ) = F.comp (reverseLoop γ) := rfl
  rw [ConfAnnulus.HasCore, hcore, hrev]
  rcases hA with h | h
  · exact Or.inl ((ContinuousMap.Homotopic.refl F).comp h)
  · exact Or.inr ((ContinuousMap.Homotopic.refl F).comp h)

/-- **Biholomorphic invariance** of `Mod_X(γ)`. -/
theorem curveMod_comp_eq {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] (F : X ≃ₜ Y)
    (hF : ∀ x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F x)
    (hF' : ∀ y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F.symm y) (γ : C(Circle, X)) :
    curveMod ((F : C(X, Y)).comp γ) = curveMod γ := by
  refine le_antisymm ?_ (curveMod_le_comp (F : C(X, Y)) hF F.injective γ)
  have h := curveMod_le_comp (F.symm : C(Y, X)) hF' F.symm.injective ((F : C(X, Y)).comp γ)
  have he : (F.symm : C(Y, X)).comp ((F : C(X, Y)).comp γ) = γ := by ext t; simp
  rwa [he] at h

end Thurston
