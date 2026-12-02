module

public import Thurston.Cylinder.CountedCylinders
public import Thurston.Cylinder.CylinderLift

@[expose] public section

/-! # Moving a lifted flat cylinder between an open covering domain and its ambient surface -/

open Set Function Topology TopologicalSpace LiZhongQC
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y]
  [IsManifold 𝓘(ℂ) ω Y] {q : X → ℂ → ℂ} {G : Y → X} {V : Opens Y}

/-- Restrict the strip of a counted ambient cylinder to the open covering domain. -/
def LiftedMaximalCylinder.toCover (D : LiftedMaximalCylinder q G V)
    (hcov : IsCoveringMap (fun y : V => G y))
    (hG : ∀ p ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G p) :
    FlatCylChart (pbQD q (fun y : V => G y)) := by
  let p : V := ⟨D.nonempty_image.choose, (D.in_locus D.nonempty_image.choose_spec).1⟩
  let F := codRestrictOpens V D.lift.F p
  have hf (z : ℂ) (hz : z ∈ flatStrip D.lift.w) : D.lift.F z ∈ V :=
    (D.in_locus ⟨z, hz, rfl⟩).1
  have hF (z : ℂ) (hz : z ∈ flatStrip D.lift.w) : (F z : Y) = D.lift.F z :=
    val_codRestrictOpens (hf z hz)
  refine ⟨F, D.lift.w, D.lift.ℓ, D.lift.hw, D.lift.hℓ, ?_, ?_, ?_⟩
  · intro z hz
    apply Subtype.ext
    rw [hF _ (flatStrip_add_real hz D.lift.ℓ), hF _ hz, D.lift.per z hz]
  · intro z hz z' hz' he
    apply D.lift.inj z hz z' hz'
    rw [← hF _ hz, ← hF _ hz', he]
  · rw [D.width]
    refine D.base.vert.lift (G := fun y : V => G y)
      (fun y => (hG y y.2).comp y
        ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero))
      (fun y => by
        obtain ⟨e, hy, he⟩ := hcov.isLocalHomeomorph y
        exact ⟨e.source, e.open_source.mem_nhds hy, by
          intro x hx x' hx' h
          exact e.injOn hx hx' (by rw [he] at h; exact h)⟩) ?_ ?_
    · intro z hz
      rw [← D.width] at hz
      exact (mdifferentiableAt_codRestrictOpens p (isOpen_flatStrip _) hf hz
        (D.lift.vert.mdifferentiableAt hz)).continuousAt
    · intro z hz
      rw [← D.width] at hz
      exact (congrArg G (hF z hz)).trans (D.proj z hz)

/-- The restriction recovers the ambient strip at every point of its domain. -/
theorem LiftedMaximalCylinder.val_toCover (D : LiftedMaximalCylinder q G V)
    (hcov : IsCoveringMap (fun y : V => G y))
    (hG : ∀ p ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G p)
    {z : ℂ} (hz : z ∈ flatStrip D.lift.w) :
    ((D.toCover hcov hG).F z : Y) = D.lift.F z :=
  val_codRestrictOpens (D.in_locus ⟨z, hz, rfl⟩).1

/-- Include a finite strip lift in the ambient surface, keeping the downstairs
maximal chart and the degree. -/
def FlatCylChart.toAmbient (hq : IsHolQuadDiff q) (D : FlatCylChart q)
    (hmax : ∀ E : FlatCylChart q, D.F '' flatStrip D.w ⊆ E.F '' flatStrip E.w →
      E.F '' flatStrip E.w ⊆ D.F '' flatStrip D.w)
    (hcov : IsCoveringMap (fun y : V => G y))
    (hG : ∀ p ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G p)
    (E : FlatCylChart (pbQD q (fun y : V => G y))) (d : ℕ)
    (hd : 0 < d) (hw : E.w = D.w) (hℓ : E.ℓ = d * D.ℓ)
    (hproj : ∀ z ∈ flatStrip E.w, G (E.F z) = D.F z) :
    LiftedMaximalCylinder q G V := by
  let F : ℂ → Y := fun z => E.F z
  let C : FlatCylChart (liftQD q G) := {
    F := F
    w := E.w
    ℓ := E.ℓ
    hw := E.hw
    hℓ := E.hℓ
    per := fun z hz => congrArg Subtype.val (E.per z hz)
    inj := fun z hz z' hz' he => E.inj z hz z' hz' (Subtype.ext he)
    vert := by
      rw [hw]
      exact D.vert.liftQD_on hq V.isOpen hG
        (injOn_nhds_of_isCoveringMap' V.isOpen hcov (fun _ _ => rfl))
        (fun z _ => (E.F z).2)
        (fun z hz => continuous_subtype_val.continuousAt.comp (E.vert z (hw.symm ▸ hz)).1)
        (fun z hz => hproj z (hw.symm ▸ hz)) }
  refine ⟨D, C, hmax, d, hd, hw, hℓ, hproj, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨(E.F z).2, ?_⟩
  have hn := (D.vert z (hw ▸ hz)).2.2.self_of_nhds
  change q (G (E.F z)) (chartAt ℂ (G (E.F z)) (G (E.F z))) ≠ 0
  rw [hproj z hz]
  intro hzero
  rw [hzero, zero_mul] at hn
  norm_num at hn

/-- The ambient punctured class uses the same core as the restriction to the
covering locus, with the latter included into the punctured surface. -/
theorem FlatCylChart.core_toAmbient
    (hq : IsHolQuadDiff q) (D : FlatCylChart q)
    (hmax : ∀ E : FlatCylChart q, D.F '' flatStrip D.w ⊆ E.F '' flatStrip E.w →
      E.F '' flatStrip E.w ⊆ D.F '' flatStrip D.w)
    (hcov : IsCoveringMap (fun y : V => G y))
    (hG : ∀ p ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G p)
    (E : FlatCylChart (pbQD q (fun y : V => G y))) (d : ℕ)
    (hd : 0 < d) (hw : E.w = D.w) (hℓ : E.ℓ = d * D.ℓ)
    (hproj : ∀ z ∈ flatStrip E.w, G (E.F z) = D.F z)
    {A : Finset Y} (hV : (V : Set Y) ⊆ puncturedOpens A) :
    ((D.toAmbient hq hmax hcov hG E d hd hw hℓ hproj).annulus hV).core =
      (⟨inclusion hV, continuous_inclusion hV⟩ : C(V, puncturedOpens A)).comp E.annulus.core := by
  let C := D.toAmbient hq hmax hcov hG E d hd hw hℓ hproj
  apply C.lift.annulus.toOpens_core
  intro z
  rfl

end Thurston
