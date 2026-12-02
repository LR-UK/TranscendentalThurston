module

public import Thurston.Levy.MeromorphicQuadraticQuotient
public import Thurston.Teichmuller.PullbackQuadDiff

@[expose] public section

/-! # Reading the normalized meromorphic phase in an embedded coordinate -/

open Set Filter Function Topology Jacobians
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

/-- At nonnegative order a meromorphic germ tends to its normalized value. -/
theorem tendsto_normalized_meromorphic_germ {f : ℂ → ℂ} {a : ℂ}
    (hf : MeromorphicAt f a) (h : 0 ≤ meromorphicOrderAt f a) :
    Tendsto f (𝓝[≠] a) (𝓝 (toMeromorphicNFAt f a a)) := by
  have ha := hf.meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt.1 h
  exact (ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
    hf.eq_nhdsNE_toMeromorphicNFAt.symm

/-- Normalization commutes with division at two regular nonzero germs. -/
theorem normalized_meromorphic_div_at_order_zero {f g : ℂ → ℂ} {a : ℂ}
    (hf : MeromorphicAt f a) (hg : MeromorphicAt g a)
    (hF : meromorphicOrderAt f a = 0) (hG : meromorphicOrderAt g a = 0) :
    toMeromorphicNFAt (f / g) a a =
      toMeromorphicNFAt f a a / toMeromorphicNFAt g a a := by
  have hDen : toMeromorphicNFAt g a a ≠ 0 :=
    hg.meromorphicOrderAt_eq_zero_iff_toMeromorphicNFAt_ne_zero.1 hG
  have hQ : meromorphicOrderAt (f / g) a = 0 := by
    rw [meromorphicOrderAt_div hf hg, hF, hG, sub_zero]
  exact toMeromorphicNFAt_self_eq_limUnder (hf.div hg) hQ.ge
    ((tendsto_normalized_meromorphic_germ hf hF.ge).div
      (tendsto_normalized_meromorphic_germ hg hG.ge) hDen)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

/-- The normalized value on the surface is the punctured-neighborhood
limit at every nonnegative-order point. -/
theorem tendsto_meromorphicFunction_holoRepr_of_order_nonneg
    (F : MeromorphicFunction X) (x : X) (h : 0 ≤ F.orderW x) :
    Tendsto F.toFun (𝓝[≠] x) (𝓝 (F.holoRepr x)) := by
  let a := chartAt ℂ x
  let c := a x
  let f := F.toFun ∘ a.symm
  have hs : x ∈ a.source := mem_chart_source ℂ x
  have ht : c ∈ a.target := a.map_source hs
  have hMer : MeromorphicAt f c := F.meromorphic x
  have hOrd : 0 ≤ meromorphicOrderAt f c := h
  have hZ := tendsto_normalized_meromorphic_germ hMer hOrd
  have hT : Tendsto F.toFun (𝓝[≠] x) (𝓝 (toMeromorphicNFAt f c c)) := by
    refine (hZ.comp (a.tendsto_nhdsNE hs)).congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (a.open_source.mem_nhds hs)] with y hy
    simp only [f, comp_apply, a.left_inv hy]
  have ht' : Tendsto a.symm (𝓝[≠] c) (𝓝[≠] x) := by
    have hs' := a.symm.tendsto_nhdsNE (x := c) (by simpa using ht)
    simpa only [c, a.left_inv hs] using hs'
  let : NeBot (𝓝[≠] x) := ht'.neBot
  have hLim : F.holoRepr x = toMeromorphicNFAt f c c := hT.limUnder_eq
  rwa [hLim]

/-- A meromorphic scalar read in an injective holomorphic coordinate has
the same order as on the surface. -/
theorem meromorphicFunction_comp_coordinate_order
    (F : MeromorphicFunction X) {e : ℂ → X} {U : Set ℂ} (hU : IsOpen U)
    (he : ∀ w ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e w) (hi : InjOn e U)
    {z : ℂ} (hz : z ∈ U) :
    MeromorphicAt (F.toFun ∘ e) z ∧ meromorphicOrderAt (F.toFun ∘ e) z = F.orderW (e z) := by
  have hChart (w : ℂ) : chartAt ℂ w = OpenPartialHomeomorph.refl ℂ := chartAt_self_eq
  let a := pbLocal e z
  have haEq (w : ℂ) : a w = chartAt ℂ (e z) (e w) := by simp [a, pbLocal, hChart]
  have hC : ContinuousOn e U := fun w hw => (he w hw).continuousAt.continuousWithinAt
  have hzD : z ∈ pbDom e U z := by
    simpa [pbDom, hChart] using And.intro hz (mem_chart_source ℂ (e z))
  have ho := isOpen_pbDom hU hC z
  have hA : AnalyticAt ℂ a z := ((differentiableOn_pbLocal he z).analyticOnNhd ho) z hzD
  have hN : deriv a z ≠ 0 :=
    deriv_pbLocal_ne_zero hU hC he (fun _ hw => ⟨U, hU.mem_nhds hw, hi⟩) hzD
  let f := F.toFun ∘ (chartAt ℂ (e z)).symm
  have hM : MeromorphicAt f (a z) := by rw [haEq]; exact F.meromorphic (e z)
  have hEq : f ∘ a =ᶠ[𝓝[≠] z] F.toFun ∘ e := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      ((he z hz).continuousAt.preimage_mem_nhds
        ((chartAt ℂ (e z)).open_source.mem_nhds (mem_chart_source ℂ (e z))))] with w hw
    change f (a w) = F.toFun (e w)
    rw [haEq]
    simp only [f, comp_apply, (chartAt ℂ (e z)).left_inv hw]
  refine ⟨(hM.comp_analyticAt hA).congr hEq, ?_⟩
  rw [meromorphicOrderAt_congr hEq.symm, meromorphicOrderAt_comp_of_deriv_ne_zero hA hN, haEq]
  rfl

/-- At every regular point the coordinate normal form agrees pointwise
with the normalized scalar on the surface. -/
theorem meromorphicFunction_holoRepr_comp_coordinate
    (F : MeromorphicFunction X) {e : ℂ → X} {U : Set ℂ} (hU : IsOpen U)
    (he : ∀ w ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e w) (hi : InjOn e U)
    {z : ℂ} (hz : z ∈ U) (h : 0 ≤ F.orderW (e z)) :
    F.holoRepr (e z) = toMeromorphicNFOn (F.toFun ∘ e) U z := by
  have hM : MeromorphicOn (F.toFun ∘ e) U :=
    fun w hw => (meromorphicFunction_comp_coordinate_order F hU he hi hw).1
  have hOrd : 0 ≤ meromorphicOrderAt (F.toFun ∘ e) z :=
    (meromorphicFunction_comp_coordinate_order F hU he hi hz).2.symm ▸ h
  have he' : Tendsto e (𝓝[≠] z) (𝓝[≠] (e z)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact (he z hz).continuousAt.continuousWithinAt
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hz),
        self_mem_nhdsWithin] with w hw hwz
      exact fun heq => hwz (hi hw hz heq)
  rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hM hz]
  exact (toMeromorphicNFAt_self_eq_limUnder (hM z hz) hOrd
    ((tendsto_meromorphicFunction_holoRepr_of_order_nonneg F (e z) h).comp he')).symm

end Thurston
