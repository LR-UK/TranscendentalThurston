module

public import Thurston.Teichmuller.PullbackExists
public import LiZhongQC.Lemmas.S32wSymmExtPunctured

@[expose] public section

/-! # Restricting holomorphic maps to open subsurfaces

Let `F : M₁ → M₂` be a map between Riemann surfaces, and let `U₁ ⊆ M₁`, `U₂ ⊆ M₂` be open. Suppose
`F` maps an open set `W` into `U₂`. Then `opensRestrict U₁ U₂ F y₀ : U₁ → U₂` is `F` on `U₁ ∩ W`.
Elsewhere it takes a junk value `y₀`.

* `continuousOn_opensRestrict`, `mdifferentiableAt_opensRestrict`,
  `exists_injOn_opensRestrict`: continuity, holomorphy and local injectivity pass from `F` on `W`
  to the restriction on `U₁ ∩ W`.

The charts of an open subset are restrictions of ambient charts (`s32w_opens_chart_facts`). So
the local expressions of the restriction agree with those of `F` near each point.

This applies the generic strict-decrease lemmas (SD2–SD4) to Li–Zhong's punctured surfaces.
-/

universe u v

open Set Filter Function TopologicalSpace LiZhongQC
open scoped Topology Manifold ContDiff

noncomputable section

namespace Thurston

variable {M₁ : Type u} [TopologicalSpace M₁] [ChartedSpace ℂ M₁] [IsManifold 𝓘(ℂ) ω M₁]
  {M₂ : Type v} [TopologicalSpace M₂] [ChartedSpace ℂ M₂] [IsManifold 𝓘(ℂ) ω M₂]
  (U₁ : Opens M₁) (U₂ : Opens M₂)

/-- The restriction of `F` to open subsets (junk value `y₀` where `F` leaves `U₂`). -/
def opensRestrict (F : M₁ → M₂) (y₀ : U₂) : U₁ → U₂ := by
  classical
  exact fun y => if h : F y ∈ U₂ then ⟨F y, h⟩ else y₀

variable {U₁ U₂}

theorem val_opensRestrict {F : M₁ → M₂} {y₀ : U₂} {y : U₁} (h : F y ∈ U₂) :
    (opensRestrict U₁ U₂ F y₀ y : M₂) = F y := by
  simp [opensRestrict, h]

variable {F : M₁ → M₂} {W : Set M₁}

theorem continuousOn_opensRestrict (y₀ : U₂) (hF : ContinuousOn F W)
    (hWU : ∀ x ∈ W, F x ∈ U₂) :
    ContinuousOn (opensRestrict U₁ U₂ F y₀) (Subtype.val ⁻¹' W) := by
  rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
  refine ContinuousOn.congr (f := F ∘ Subtype.val)
    (hF.comp continuous_subtype_val.continuousOn fun _ hy => hy) fun y hy => ?_
  simp only [Function.comp_apply, val_opensRestrict (hWU _ hy)]

theorem mdifferentiableAt_opensRestrict (y₀ : U₂) (hWo : IsOpen W) (hF : ContinuousOn F W)
    (hWU : ∀ x ∈ W, F x ∈ U₂) {y : U₁} (hy : (y : M₁) ∈ W)
    (hFd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F y) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (opensRestrict U₁ U₂ F y₀) y := by
  set g := opensRestrict U₁ U₂ F y₀ with hg
  have hWo' : IsOpen (Subtype.val ⁻¹' W : Set U₁) := hWo.preimage continuous_subtype_val
  rw [mdifferentiableAt_iff_chart (mem_chart_source ℂ y) (mem_chart_source ℂ (g y))]
  refine ⟨(continuousOn_opensRestrict y₀ hF hWU).continuousAt (hWo'.mem_nhds hy), ?_⟩
  have hd := ((mdifferentiableAt_iff_chart (mem_chart_source ℂ (y : M₁))
    (mem_chart_source ℂ (F y))).1 hFd).2
  obtain ⟨hU1, hU2, -⟩ := s32w_opens_chart_facts U₁ y
  obtain ⟨-, hV2, -⟩ := s32w_opens_chart_facts U₂ (g y)
  have hgy : ((g y : U₂) : M₂) = F y := val_opensRestrict (hWU _ hy)
  have hpt : chartAt ℂ y y = chartAt ℂ (y : M₁) (y : M₁) := hU2 y
  rw [hpt]
  refine hd.congr_of_eventuallyEq ?_
  have hN : (chartAt ℂ y).target ∩ (chartAt ℂ y).symm ⁻¹' (Subtype.val ⁻¹' W) ∈
      𝓝 (chartAt ℂ (y : M₁) (y : M₁)) := by
    rw [← hpt]
    exact ((chartAt ℂ y).isOpen_inter_preimage_symm hWo').mem_nhds
      ⟨(chartAt ℂ y).map_source (mem_chart_source ℂ y), by
        rw [mem_preimage, (chartAt ℂ y).left_inv (mem_chart_source ℂ y)]; exact hy⟩
  filter_upwards [hN] with z hz
  obtain ⟨-, hz2⟩ := hU1 z hz.1
  have hval : ((g ((chartAt ℂ y).symm z) : U₂) : M₂) = F ((chartAt ℂ (y : M₁)).symm z) := by
    rw [val_opensRestrict (hWU _ hz.2), hz2]
  simp only [Function.comp_apply]
  rw [hV2, hval, hgy]

theorem exists_injOn_opensRestrict (y₀ : U₂) (hWo : IsOpen W) (hWU : ∀ x ∈ W, F x ∈ U₂)
    {y : U₁} (hy : (y : M₁) ∈ W) (hinj : ∃ N ∈ 𝓝 (y : M₁), InjOn F N) :
    ∃ N ∈ 𝓝 y, InjOn (opensRestrict U₁ U₂ F y₀) N := by
  obtain ⟨N, hN, hFN⟩ := hinj
  refine ⟨Subtype.val ⁻¹' (N ∩ W),
    continuous_subtype_val.continuousAt.preimage_mem_nhds (inter_mem hN (hWo.mem_nhds hy)), ?_⟩
  intro a ha b hb hab
  have e : F a = F b := by
    rw [← val_opensRestrict (y₀ := y₀) (hWU _ ha.2), ← val_opensRestrict (y₀ := y₀) (hWU _ hb.2),
      hab]
  exact Subtype.ext (hFN ha.1 hb.1 e)

end Thurston

end
