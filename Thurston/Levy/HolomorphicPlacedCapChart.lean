module

public import Thurston.Levy.PuncturedEndAtlas
public import Thurston.Topology.SurfaceInvarianceOfDomain

@[expose] public section

/-! # Holomorphic coordinates on the placed cap annulus -/

open Set Filter Function Topology TauCeti
open scoped Manifold ContDiff
noncomputable section
namespace Thurston

/-- A holomorphic injective parametrization of a nonempty plane domain
is the inverse of a holomorphic chart with that domain as target. -/
theorem exists_holomorphic_chart_of_injOn
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    {U : Set ℂ} (hU : IsOpen U) (hne : U.Nonempty) {g : ℂ → X}
    (hHol : ∀ z ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g z) (hi : InjOn g U) :
    ∃ e : OpenPartialHomeomorph X ℂ, e.target = U ∧ EqOn e.symm g U ∧
      e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X := by
  let V : TopologicalSpace.Opens ℂ := ⟨U, hU⟩
  let F (z : V) := g z
  have hV : Nonempty V := by obtain ⟨z, hz⟩ := hne; exact ⟨⟨z, hz⟩⟩
  have hCont : ContinuousOn g U := fun z hz => (hHol z hz).continuousAt.continuousWithinAt
  have hF : IsOpenEmbedding F := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
    · exact continuousOn_iff_continuous_domRestrict.1 hCont
    · intro x y h
      exact Subtype.ext (hi x.2 y.2 h)
    · intro W hW
      have h : IsOpen ((Subtype.val : V → ℂ) '' W) := hU.isOpenMap_subtype_val W hW
      rw [show F '' W = g '' ((Subtype.val : V → ℂ) '' W) by rw [image_image]]
      exact isOpen_image_of_continuousOn_injOn_surface h
        (hCont.mono (image_subset_iff.2 fun x _ => x.2)) (hi.mono (image_subset_iff.2 fun x _ => x.2))
  let e := (V.openPartialHomeomorphSubtypeCoe hV).lift_openEmbedding hF
  have hTarget : e.target = U := by simp [e, V]
  have hInv (z : ℂ) (hz : z ∈ U) : e.symm z = g z := by
    let w : V := ⟨z, hz⟩
    have hw : F w ∈ e.source := by
      simp [e]
    have hew : e (F w) = z := OpenPartialHomeomorph.lift_openEmbedding_apply _ hF
    calc
      e.symm z = F w := hew ▸ e.left_inv hw
      _ = g z := rfl
  refine ⟨e, hTarget, hInv, ?_⟩
  apply e.mem_maximalAtlas_of_contMDiffOn_symm
  rw [hTarget]
  apply MDifferentiableOn.contMDiffOn _ hU
  intro z hz
  apply MDifferentiableAt.mdifferentiableWithinAt
  apply (hHol z hz).congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hz] with w hw
  exact hInv w hw

end Thurston
