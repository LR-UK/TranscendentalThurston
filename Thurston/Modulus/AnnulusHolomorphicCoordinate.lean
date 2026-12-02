module

public import Thurston.Modulus.AnnulusTransition
public import Thurston.Modulus.RadialAnnulusStretch
public import Thurston.Teichmuller.PullbackCoeff
public import Thurston.Analysis.BeltramiTransition

@[expose] public section

/-! # Holomorphic annulus coordinates and local radial stretching -/

open Set Function Filter Topology LiZhongQC
open scoped Manifold ContDiff
noncomputable section

namespace Thurston.ConfAnnulus

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) 1 X]

/-- The inverse of an embedded conformal annulus is holomorphic on its image. -/
theorem mdifferentiableAt_invFunOn (B : ConfAnnulus X) {x : X}
    (hx : x ∈ B.e '' B.dom) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (invFunOn B.e B.dom) x := by
  obtain ⟨w, hw, rfl⟩ := hx
  have ho : IsOpen B.dom := isOpen_annulus _ _
  have hN : ∀ᶠ z in 𝓝 w, z ∈ B.dom := ho.mem_nhds hw
  obtain ⟨s, hd, hl, hr⟩ := MS.exists_holomorphic_localInverse
    (g := B.e) (u := w) (hN.mono fun z hz => B.holo z hz)
    ⟨B.dom, ho.mem_nhds hw, B.inj⟩
  have hs : s (B.e w) = w := hl.self_of_nhds
  have hmem : ∀ᶠ x in 𝓝 (B.e w), s x ∈ B.dom :=
    hd.self_of_nhds.continuousAt.eventually (ho.mem_nhds (hs.symm ▸ hw))
  refine hd.self_of_nhds.congr_of_eventuallyEq ?_
  filter_upwards [hmem, hr] with x hx hright
  have hB : InjOn B.e B.dom := B.inj
  calc
    invFunOn B.e B.dom x = invFunOn B.e B.dom (B.e (s x)) :=
      congrArg (invFunOn B.e B.dom) hright.symm
    _ = s x := hB.leftInvOn_invFunOn hx

/-- Radially stretching an annular coordinate in the unit disc gives a
uniformly quasiconformal map on the image of the annulus. -/
theorem locallyKQC_radial_coordinate (B : ConfAnnulus X) (hR : B.r₂ ≤ 1)
    {K : ℝ} (hK : 1 ≤ K) :
    IsLocallyKQCOn K (radialAnnulusStretch K ∘ invFunOn B.e B.dom) (B.e '' B.dom) := by
  let V := B.e '' B.dom
  let ξ := invFunOn B.e B.dom
  have hξ (x : X) (hx : x ∈ V) : ξ x ∈ B.dom := invFunOn_mem hx
  have hInv (x : X) (hx : x ∈ V) : B.e (ξ x) = x :=
    (show SurjOn B.e B.dom V from fun _ h => h).rightInvOn_invFunOn hx
  intro x hx
  let c := chartAt ℂ x
  let U := c.target ∩ c.symm ⁻¹' V
  have ho : IsOpen U := c.isOpen_inter_preimage_symm B.isOpen_image_dom
  have hxU : c x ∈ U := ⟨c.map_source (mem_chart_source ℂ x), by
    change c.symm (c x) ∈ V
    rw [c.left_inv (mem_chart_source ℂ x)]
    exact hx⟩
  refine ⟨U, ho, hxU, ?_, ?_, ?_⟩
  · intro z hz
    simpa [chartDomain, chartAt_self_eq] using hz.1
  · intro y hy
    obtain ⟨z, hz, he⟩ := hy
    exact he ▸ hz.2
  · have hD : DifferentiableOn ℂ (ξ ∘ c.symm) U := by
      intro z hz
      exact (mdifferentiableAt_iff_differentiableAt.1
        ((B.mdifferentiableAt_invFunOn hz.2).comp z
          (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ x) hz.1))).differentiableWithinAt
    have hI : InjOn (ξ ∘ c.symm) U := by
      intro z hz w hw he
      apply c.symm.injOn hz.1 hw.1
      simpa only [comp_apply, hInv _ hz.2, hInv _ hw.2] using congrArg B.e he
    have hS : (ξ ∘ c.symm) '' U ⊆ unitDisc := by
      rintro _ ⟨z, hz, rfl⟩
      simpa only [unitDisc, Metric.mem_ball, dist_zero_right, comp_apply] using
        (hξ _ hz.2).2.trans_le hR
    simpa [chartExpr, chartAt_self_eq, Function.comp_assoc] using
      isKQC_comp_conformal ho hD hI hS (radialAnnulusStretch_isKQC hK)

end Thurston.ConfAnnulus