module

public import Thurston.Teichmuller.LocalHolomorphicQC
public import Mathlib.Analysis.Analytic.IsolatedZeros

@[expose] public section

/-! # Isolated fibres of open holomorphic maps -/

open Set Topology Filter Function LiZhongQC
open scoped Manifold ContDiff

namespace Thurston

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace ℂ X] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 X] [IsManifold 𝓘(ℂ) 1 Y]

/-- An open holomorphic surface map has discrete fibres. This local
argument applies in a chart at a pole just as at a finite value. -/
theorem eventually_ne_of_open_holomorphic
    {G : X → Y} {V : Set X} (hV : IsOpen V)
    (hG : ∀ x ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G x)
    (ho : ∀ W : Set X, IsOpen W → W ⊆ V → IsOpen (G '' W))
    (hne : ∀ y : Y, NeBot (𝓝[≠] y)) {x : X} (hx : x ∈ V) :
    ∀ᶠ z in 𝓝[≠] x, G z ≠ G x := by
  let e := chartAt ℂ x
  let e' := chartAt ℂ (G x)
  let F := chartExpr e e' G
  let O := chartDomain e e' G ∩ e.symm ⁻¹' V
  have hC : ContinuousOn G V := fun y hy => (hG y hy).continuousAt.continuousWithinAt
  have hO : IsOpen O := by
    change IsOpen ((e.target ∩ e.symm ⁻¹' (G ⁻¹' e'.source)) ∩ e.symm ⁻¹' V)
    rw [inter_assoc, ← preimage_inter, inter_comm (G ⁻¹' e'.source)]
    exact e.isOpen_inter_preimage_symm (hC.isOpen_inter_preimage hV e'.open_source)
  have hxS : x ∈ e.source := mem_chart_source ℂ x
  have hxO : e x ∈ O := by
    refine ⟨⟨e.map_source hxS, ?_⟩, ?_⟩
    · change G (e.symm (e x)) ∈ e'.source
      rw [e.left_inv hxS]
      exact mem_chart_source ℂ (G x)
    · change e.symm (e x) ∈ V
      rwa [e.left_inv hxS]
  have hFD : DifferentiableOn ℂ F O := by
    intro z hz
    have h : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F z :=
      (((contMDiffAt_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) (G x)) hz.1.2).mdifferentiableAt
        one_ne_zero).comp _ (hG _ hz.2)).comp z
        ((contMDiffAt_symm_of_mem_maximalAtlas
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) x) hz.1.1).mdifferentiableAt
          one_ne_zero)
    exact (mdifferentiableAt_iff_differentiableAt.1 h).differentiableWithinAt
  have hFA : AnalyticAt ℂ F (e x) := hFD.analyticAt (hO.mem_nhds hxO)
  have he_n : ∀ᶠ z in 𝓝 x, z ∈ e.source := e.open_source.mem_nhds hxS
  have he_V : ∀ᶠ z in 𝓝 x, z ∈ V := hV.mem_nhds hx
  have he' : ∀ᶠ z in 𝓝 x, G z ∈ e'.source :=
    (hG x hx).continuousAt.eventually (e'.open_source.mem_nhds (mem_chart_source ℂ (G x)))
  have heT : Tendsto e (𝓝 x) (𝓝 (e x)) := (e.continuousAt hxS).tendsto
  have hValue (z : X) (hz : z ∈ e.source) : F (e z) = e' (G z) := by
    change e' (G (e.symm (e z))) = e' (G z)
    rw [e.left_inv hz]
  have hFne : ∀ᶠ z in 𝓝[≠] (e x), F z ≠ F (e x) := by
    rcases (hFA.sub analyticAt_const).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exfalso
      have ht : ∀ᶠ z in 𝓝 x, z ∈ V ∧ G z = G x := by
        filter_upwards [he_V, he_n, he', heT.eventually h] with z hzV hzS hzS' hz
        refine ⟨hzV, e'.injOn hzS' (mem_chart_source ℂ (G x)) ?_⟩
        have hEq : F (e z) = F (e x) := sub_eq_zero.1 hz
        simpa only [hValue _ hzS, hValue _ hxS] using hEq
      obtain ⟨W, hW, hWo, hxW⟩ := mem_nhds_iff.1 ht
      have hImage : G '' W = {G x} := by
        apply subset_antisymm
        · rintro _ ⟨z, hz, rfl⟩
          exact (hW hz).2
        · exact singleton_subset_iff.2 ⟨x, hxW, rfl⟩
      haveI : NeBot (𝓝[≠] (G x)) := hne (G x)
      exact not_isOpen_singleton _ (hImage ▸ ho W hWo fun _ hz => (hW hz).1)
    · exact h.mono fun _ hz he => hz (sub_eq_zero.2 he)
  have heTp : Tendsto e (𝓝[≠] x) (𝓝[≠] (e x)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨heT.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [he_n.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hzx
    exact fun he => hzx (e.injOn hz hxS he)
  filter_upwards [heTp.eventually hFne, he_n.filter_mono nhdsWithin_le_nhds] with z hz hzs heq
  exact hz (by rw [hValue z hzs, hValue x hxS, heq])

end Thurston
