module

public import Thurston.Levy.PlanarFlatCylinder
public import Thurston.Cylinder.CylinderFromCore
public import Thurston.Cylinder.CaseERay
public import Thurston.Analysis.BranchNormal
public import Thurston.Topology.NullhomotopicLift
public import Thurston.Topology.SerialBridge

@[expose] public section

/-! # Essentiality of a flat cylinder core in the punctured surface -/

open Set Metric Complex Function Topology LiZhongQC
open scoped Manifold ContDiff
noncomputable section

namespace Thurston

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

/-- A horizontal core of a regular cylinder has no closed lift to a
holomorphic disc cover. Such a lift would extend across the strip and
give a closed regular flat leaf for a holomorphic coefficient in the disc. -/
theorem FlatCylChart.no_closed_horizontal_lift_to_disc
    {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q) (D : FlatCylChart q)
    {G : ℂ → X} (hcov : IsCoveringMap (fun z : unitDiscOpens => G z))
    (hG : ∀ z ∈ unitDisc, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G z)
    {h : ℝ} (hh : h ∈ Ioo 0 D.w) {β : C(Circle, X)}
    (hβ : ∀ t : ℝ, β (Circle.exp (2 * Real.pi * t)) =
      D.F ((D.ℓ : ℂ) * (t : ℂ) + (h : ℂ) * I))
    (hβinj : Injective β)
    (α : C(Circle, unitDiscOpens)) (hα : ∀ θ, G (α θ) = β θ) : False := by
  have hG' (z : unitDiscOpens) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun x : unitDiscOpens => G x) z :=
    (hG z z.2).comp z ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
  have hαinj : Injective α := fun s t he => hβinj ((hα s).symm.trans ((congrArg (fun x : unitDiscOpens => G x) he).trans (hα t)))
  obtain ⟨E, hw, -, hProj, -⟩ := D.exists_closed_lift_of_horizontalCore hcov hG' hh
    (d := 1) Nat.one_pos hαinj hβ (fun θ => by simpa [circlePower] using hα θ)
  let F (z : ℂ) : ℂ := E.F z
  have hOpen : IsOpen unitDisc := isOpen_ball
  have hMap : MapsTo F (flatStrip E.w) unitDisc := fun z _ => (E.F z).2
  have hVert : IsVerticalCylinderChart (pbQD q G) F E.w := by
    rw [hw]
    apply D.vert.lift_on hOpen hG (injOn_nhds_of_isCoveringMap' hOpen hcov (fun _ _ => rfl))
    · exact fun z _ => (E.F z).2
    · intro z hz
      exact continuous_subtype_val.continuousAt.comp (E.vert z (hw.symm ▸ hz)).1
    · exact fun z hz => hProj z (hw.symm ▸ hz)
  let B : FlatCylChart (pbQD q G) :=
    ⟨F, E.w, E.ℓ, E.hw, E.hℓ, fun z hz => congrArg Subtype.val (E.per z hz),
      fun z hz w hw' he => E.inj z hz w hw' (Subtype.ext he), hVert⟩
  exact no_flatCylinder_in_holomorphic_disc (differentiableOn_pbQD_diagonal hq hOpen hG)
    B hMap.image_subset

/-- An actual flat cylinder core is essential in a punctured surface
uniformized by the holomorphic disc. -/
theorem FlatCylChart.isEssentialLoop_core_of_holoDiscCover
    [T2Space X] {A : Finset X} {π : ℂ → X}
    (hπ : MS.IsHoloDiscCover (A : Set X) π)
    {q : puncturedOpens A → ℂ → ℂ} (hq : IsHolQuadDiff q) (D : FlatCylChart q) :
    IsEssentialLoop D.annulus.core := by
  have hh : D.w / 2 ∈ Ioo 0 D.w := ⟨by linarith [D.hw], by linarith [D.hw]⟩
  obtain ⟨β, hInj, hCore, hβ⟩ := D.exists_horizontalLoop hh
  intro y hy
  obtain ⟨α, hα⟩ := hπ.exists_closed_lift β ⟨y, hCore.trans hy⟩
  let G := codRestrictOpens (puncturedOpens A) π (β 1)
  have hMem (z : ℂ) (hz : z ∈ unitDisc) : π z ∈ puncturedOpens A :=
    hπ.not_mem z (mem_ball_zero_iff.1 hz)
  let e : unitDiscOpens ≃ₜ MS.IsHoloDiscCover.Tot π (A : Set X) :=
    { toFun := fun x => ⟨x, hMem x x.2⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_id.subtype_mk _
      continuous_invFun := continuous_subtype_val }
  have hCov : IsCoveringMap (fun z : unitDiscOpens => G z) := by
    have hEq : (fun z : unitDiscOpens => G z) =
        ((A : Set X)ᶜ).restrictPreimage (MS.IsHoloDiscCover.discMap π) ∘ e := by
      funext z
      exact Subtype.ext (val_codRestrictOpens (hMem z z.2))
    rw [hEq]
    exact hπ.isCoveringMap_tot.comp_homeomorph e
  have hG (z : ℂ) (hz : z ∈ unitDisc) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G z :=
    mdifferentiableAt_codRestrictOpens (β 1) isOpen_ball hMem hz
      (hπ.mdiff z (mem_ball_zero_iff.1 hz))
  exact D.no_closed_horizontal_lift_to_disc hq hCov hG hh hβ hInj α
    (fun θ => Subtype.ext ((val_codRestrictOpens (hMem (α θ) (α θ).2)).trans (hα θ)))

end Thurston

