module

public import Thurston.Teichmuller.TotalIterateHyp

@[expose] public section

/-! # Local conformality of holomorphic unbranched maps -/

open Set Filter Topology Function LiZhongQC
open scoped Manifold ContDiff

namespace Thurston

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace ℂ X] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 X] [IsManifold 𝓘(ℂ) 1 Y]

/-- A holomorphic map with injective neighbourhoods is locally 1-quasiconformal
on the open set where these hypotheses hold. -/
theorem isLocallyKQCOn_one_of_mdifferentiableAt_of_locallyInjOn
    {G : X → Y} {V : Set X} (hV : IsOpen V)
    (hG : ∀ x ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G x)
    (hinj : ∀ x ∈ V, ∃ U ∈ 𝓝 x, InjOn G U) :
    IsLocallyKQCOn 1 G V := by
  intro x hx
  obtain ⟨U, hU, hUi⟩ := hinj x hx
  obtain ⟨D, hDU, hDo, hxD⟩ := mem_nhds_iff.1 (inter_mem hU (hV.mem_nhds hx))
  let e := chartAt ℂ x
  let e' := chartAt ℂ (G x)
  let O := chartDomain e e' G ∩ e.symm ⁻¹' D
  have hC : ContinuousOn G D := fun y hy => (hG y (hDU hy).2).continuousAt.continuousWithinAt
  have hO : IsOpen O := by
    change IsOpen ((e.target ∩ e.symm ⁻¹' (G ⁻¹' e'.source)) ∩ e.symm ⁻¹' D)
    rw [inter_assoc, ← preimage_inter, inter_comm (G ⁻¹' e'.source)]
    exact e.isOpen_inter_preimage_symm (hC.isOpen_inter_preimage hDo e'.open_source)
  have hxO : e x ∈ O := by
    have hxS := mem_chart_source ℂ x
    refine ⟨⟨e.map_source hxS, ?_⟩, ?_⟩
    · change G (e.symm (e x)) ∈ e'.source
      rw [e.left_inv hxS]
      exact mem_chart_source ℂ (G x)
    · change e.symm (e x) ∈ D
      rwa [e.left_inv hxS]
  have hConf := isConformalOnto_chartExpr (φ := G) (S := D)
    (fun y hy => hG y (hDU hy).2) (hUi.mono fun _ hy => (hDU hy).1)
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) x)
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) (G x))
  refine ⟨O, hO, hxO, inter_subset_left, ?_, isKQC_one_of_conformal hO hConf⟩
  rintro _ ⟨z, hz, rfl⟩
  exact (hDU hz.2).2

/-- The local chart condition only depends on the map on the region in question. -/
theorem IsLocallyKQCOn.congrOn {G F : X → Y} {V : Set X} {K : ℝ}
    (hG : IsLocallyKQCOn K G V) (he : EqOn G F V) : IsLocallyKQCOn K F V := by
  intro x hx
  obtain ⟨O, hO, hxO, hOD, hOV, hQC⟩ := hG x hx
  have hEq z (hz : z ∈ O) : G ((chartAt ℂ x).symm z) = F ((chartAt ℂ x).symm z) :=
    he (hOV ⟨z, hz, rfl⟩)
  rw [he hx] at hOD hQC
  refine ⟨O, hO, hxO, ?_, hOV, ad_isKQC_congr hQC ?_⟩
  · intro z hz
    have h := hOD hz
    refine ⟨h.1, ?_⟩
    change F ((chartAt ℂ x).symm z) ∈ (chartAt ℂ (F x)).source
    rw [← hEq z hz]
    exact h.2
  · intro z hz
    unfold chartExpr
    simp only [Function.comp_apply]
    rw [hEq z hz]

end Thurston
