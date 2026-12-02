module

public import Thurston.Cylinder.CylinderData
public import Thurston.Modulus.QCDistortion
public import Thurston.Modulus.SerialFamily
public import Thurston.MS.LocalInverse

@[expose] public section

/-! # The modulus of an embedded annulus depends only on its image -/

open Set Filter Function Topology LiZhongQC
open scoped Manifold ContDiff

noncomputable section

namespace Thurston.ConfAnnulus

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

/-- Two conformal annular parametrisations of the same open subset have equal modulus. -/
theorem mod_eq_of_image_eq {D E : ConfAnnulus X} (h : D.image = E.image) : D.mod = E.mod := by
  let g := Function.invFunOn E.e E.dom
  let T := g ∘ D.e
  have hD : IsOpen D.dom := isOpen_annulus _ _
  have hE : IsOpen E.dom := isOpen_annulus _ _
  have hDE (z : ℂ) (hz : z ∈ D.dom) : D.e z ∈ E.e '' E.dom := by
    have hm : D.e z ∈ D.image := mem_image_of_mem D.e hz
    rw [h] at hm
    exact hm
  have hT (z : ℂ) (hz : z ∈ D.dom) : T z ∈ E.dom := Function.invFunOn_mem (hDE z hz)
  have hproj (z : ℂ) (hz : z ∈ D.dom) : E.e (T z) = D.e z := Function.invFunOn_eq (hDE z hz)
  have hTin : InjOn T D.dom := fun z hz w hw he => D.inj hz hw
    ((hproj z hz).symm.trans ((congrArg E.e he).trans (hproj w hw)))
  have hTsur : T '' D.dom = E.dom := by
    apply Subset.antisymm
    · exact image_subset_iff.2 hT
    · intro w hw
      have hm : E.e w ∈ E.image := mem_image_of_mem E.e hw
      rw [← h] at hm
      obtain ⟨z, hz, hzw⟩ := hm
      exact ⟨z, hz, E.inj (hT z hz) hw ((hproj z hz).trans hzw)⟩
  have hTc : ContinuousOn T D.dom :=
    (continuousOn_invFunOn_of_injOn hE E.continuousOn_e E.inj).comp D.continuousOn_e hDE
  have hTd : DifferentiableOn ℂ T D.dom := by
    intro z hz
    obtain ⟨J, hJ, hJE⟩ := MS.exists_localInverse_of_isOpen hE E.holo
      (fun w hw => ⟨E.dom, hE.mem_nhds hw, E.inj⟩) (T z) (hT z hz)
    have hJ' : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) J (D.e z) := by rwa [hproj z hz] at hJ
    have hJT : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (J ∘ D.e) z := hJ'.comp z (D.holo z hz)
    have he : T =ᶠ[𝓝 z] J ∘ D.e := by
      filter_upwards [(hTc.continuousAt (hD.mem_nhds hz)).eventually hJE, hD.mem_nhds hz] with w hw hwD
      exact hw.symm.trans (congrArg J (hproj w hwD))
    exact (hJT.congr_of_eventuallyEq he).differentiableAt.differentiableWithinAt
  change confMod D.dom = confMod E.dom
  unfold confMod
  congr 1
  exact thm2_2_dcModulus_conformal_invariant (isDoublyConnected_annulus D.pos D.lt)
    ⟨T, hTd, hTin, hTsur⟩

end Thurston.ConfAnnulus

