module

public import Thurston.Cylinder.RayTeich
public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
public import Mathlib.Analysis.Complex.CoveringMap

@[expose] public section

/-! # Lifted-cylinder data (ANSWER Q0006)

Each lift `D ∈ D_α` is represented by a flat-strip chart `F_D` of width `w_D > 0` and period
`ℓ_D > 0`, periodic and injective modulo `ℓ_D` (the hypotheses of `ConfAnnulus.ofPeriodic`), and a
vertical cylinder chart of the lifted differential (`IsVerticalCylinderChart`). It gives an embedded
annulus of modulus `w_D / ℓ_D` with image `F_D(strip)`.

* `FlatCylChart`, `FlatCylChart.annulus`, `FlatCylChart.mod_annulus`, `FlatCylChart.image_annulus`.
* `continuousOn_invFunOn_of_injOn`; `FlatCylChart.exists_strip_lift`: curves in the cylinder lift to
  the strip (annulus pullback, `isCoveringMap_exp`, strip coordinate).
-/

open Set Complex
open scoped Manifold ENNReal

noncomputable section

namespace Thurston

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]


/-- **Continuous inverse on the image** (invariance of domain): a continuous map injective on an open
`U ⊆ ℂ` into a Riemann surface has a continuous inverse on `f(U)`. -/
theorem continuousOn_invFunOn_of_injOn {f : ℂ → Y} {U : Set ℂ} (hU : IsOpen U)
    (hf : ContinuousOn f U) (hinj : InjOn f U) :
    ContinuousOn (Function.invFunOn f U) (f '' U) := by
  rw [continuousOn_open_iff ((hU.image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ) hf hinj rfl))]
  intro W hW
  have hWU : IsOpen (f '' (W ∩ U)) :=
    (hW.inter hU).image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ) (hf.mono inter_subset_right)
      (hinj.mono inter_subset_right) rfl
  convert hWU.inter ((hU.image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ) hf hinj rfl)) using 1
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hgW⟩
    have hgW' : Function.invFunOn f U (f x) ∈ W := hgW
    rw [hinj.leftInvOn_invFunOn hx] at hgW'
    exact ⟨⟨x, ⟨hgW', hx⟩, rfl⟩, x, hx, rfl⟩
  · rintro ⟨⟨x, ⟨hxW, hxU⟩, rfl⟩, -⟩
    refine ⟨⟨x, hxU, rfl⟩, ?_⟩
    show Function.invFunOn f U (f x) ∈ W
    rw [hinj.leftInvOn_invFunOn hxU]
    exact hxW
/-- A flat cylinder chart of a quadratic differential `q` (ANSWER Q0006). -/
structure FlatCylChart (q : Y → ℂ → ℂ) where
  /-- The strip map. -/
  F : ℂ → Y
  /-- The height. -/
  w : ℝ
  /-- The flat circumference (period). -/
  ℓ : ℝ
  hw : 0 < w
  hℓ : 0 < ℓ
  per : ∀ ζ ∈ flatStrip w, F (ζ + ℓ) = F ζ
  inj : ∀ ζ ∈ flatStrip w, ∀ ζ' ∈ flatStrip w, F ζ = F ζ' → ∃ n : ℤ, ζ' = ζ + n * ℓ
  vert : IsVerticalCylinderChart q F w

namespace FlatCylChart

variable {q : Y → ℂ → ℂ} (D : FlatCylChart q)

/-- The embedded annulus of a flat cylinder chart. -/
def annulus : ConfAnnulus Y :=
  ConfAnnulus.ofPeriodic D.hw D.hℓ (fun _ hζ => D.vert.mdifferentiableAt hζ) D.per D.inj

/-- The modulus of the cylinder is `w / ℓ`. -/
theorem mod_annulus : D.annulus.mod = ENNReal.ofReal (D.w / D.ℓ) :=
  ConfAnnulus.mod_ofPeriodic D.hw D.hℓ _ D.per D.inj

/-- The image of the cylinder is `F(strip)`. -/
theorem image_annulus : D.annulus.image = D.F '' flatStrip D.w :=
  ConfAnnulus.image_ofPeriodic D.hw D.hℓ _ D.per D.inj


/-- The strip map at a logarithm: `F(ℓ L/(2πi)) = e(exp L)` and `ℓ L/(2πi)` lies in the strip,
whenever `exp L` lies in the annulus (branches differ by periods). -/
theorem strip_of_log (L : ℂ) (hL : exp L ∈ LiZhongQC.annulus D.annulus.r₁ D.annulus.r₂) :
    D.ℓ * L / (2 * Real.pi * I) ∈ flatStrip D.w ∧
      D.F (D.ℓ * L / (2 * Real.pi * I)) = D.annulus.e (exp L) := by
  have hmem := stripCoord_mem D.hℓ hL
  have hne : exp L ≠ 0 := exp_ne_zero L
  obtain ⟨n, hn⟩ := stripCoord_branch D.hℓ (exp_log hne).symm
  have hn' : D.ℓ * L / (2 * Real.pi * I) = stripCoord D.ℓ (exp L) + n * D.ℓ := hn
  rw [hn']
  refine ⟨by simpa using flatStrip_add_real hmem (n * D.ℓ), ?_⟩
  rw [periodic_int_of_strip D.per n _ hmem]
  rfl

/-- **Strip lifts of curves in a flat cylinder** (ANSWER Q0006, compatible strip lifts): every curve
in the cylinder lifts to the strip. Pull back to the annulus (`continuousOn_invFunOn_of_injOn`),
lift through `exp` (`isCoveringMap_exp`), and rescale by `ℓ/(2πi)`. -/
theorem exists_strip_lift (γ : C(unitInterval, Y)) (hγ : ∀ t, γ t ∈ D.F '' flatStrip D.w) :
    ∃ ζ : C(unitInterval, ℂ), (∀ t, ζ t ∈ flatStrip D.w) ∧ ∀ t, D.F (ζ t) = γ t := by
  set E := D.annulus with hE
  set A := LiZhongQC.annulus E.r₁ E.r₂ with hA
  have hAo : IsOpen A := LiZhongQC.isOpen_annulus _ _
  have heimg : D.F '' flatStrip D.w = E.e '' A := by rw [← D.image_annulus]; rfl
  have hec : ContinuousOn E.e A := fun z hz => (E.holo z hz).continuousAt.continuousWithinAt
  have hγA : ∀ t, γ t ∈ E.e '' A := fun t => heimg ▸ hγ t
  set g := Function.invFunOn E.e A with hg
  have hgc : ContinuousOn g (E.e '' A) := continuousOn_invFunOn_of_injOn hAo hec E.inj
  have hgA : ∀ t, g (γ t) ∈ A := fun t => Function.invFunOn_mem (hγA t)
  have hge : ∀ t, E.e (g (γ t)) = γ t := fun t => Function.invFunOn_eq (hγA t)
  have hβc : Continuous fun t => g (γ t) :=
    hgc.comp_continuous γ.continuous hγA
  have hne : ∀ t, g (γ t) ≠ 0 := fun t =>
    norm_pos_iff.1 ((le_of_lt E.pos).trans_lt (hgA t).1)
  set β : C(unitInterval, {z : ℂ // z ≠ 0}) :=
    ⟨fun t => ⟨g (γ t), hne t⟩, hβc.subtype_mk _⟩ with hβ
  have h0 : β 0 = (⟨exp (log (g (γ 0))), exp_ne_zero _⟩ : {z : ℂ // z ≠ 0}) :=
    Subtype.ext (exp_log (hne 0)).symm
  set Λ := isCoveringMap_exp.liftPath β (log (g (γ 0))) h0 with hΛ
  have hΛl := isCoveringMap_exp.liftPath_lifts β (log (g (γ 0))) h0
  have hexp : ∀ t, exp (Λ t) = g (γ t) := fun t =>
    congrArg Subtype.val (congrFun hΛl t)
  refine ⟨⟨fun t => D.ℓ * Λ t / (2 * Real.pi * I), by fun_prop⟩, fun t => ?_, fun t => ?_⟩
  · have := (strip_of_log D (Λ t) (by rw [hexp]; exact hgA t)).1
    exact this
  · have := (strip_of_log D (Λ t) (by rw [hexp]; exact hgA t)).2
    show D.F (D.ℓ * Λ t / (2 * Real.pi * I)) = γ t
    rw [this, hexp, hge]
end FlatCylChart

end Thurston
