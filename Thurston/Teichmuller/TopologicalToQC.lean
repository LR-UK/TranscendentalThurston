module

public import Thurston.Teichmuller.TopologicalRealisation
public import Thurston.Teichmuller.CountableQCRemovability
public import Thurston.Teichmuller.PullbackMap
public import Thurston.Teichmuller.CountFibres

@[expose] public section

/-! # Quasiconformal source markings for a one-point omitted domain -/

open Set Function Filter Topology LiZhongQC SurfaceDynamics
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

/-- A marked pullback with the chosen target structure makes the source
marking quasiconformal. This comparison applies to total maps as well as
maps whose domain has countable complement. -/
theorem TopologicalHolomorphicRealisation.source_quasiconformal_of_markedPullback
    {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ) ω S] {f : LocalMap S} {A : Set S} (R : TopologicalHolomorphicRealisation f A)
    (hf : Continuous f.map) (hOpen : IsOpenMap f.map) (hA : A.Finite)
    (hSing : f.singularValues ⊆ A) (hW : ((f.source : Set S)ᶜ : Set S).Countable)
    (hT : IsQuasiconformal R.markTarget) {b : MarkedStructure S}
    (hb : IsMarkedPullback f ⟨R.carrier, R.markTarget, hT⟩ b) :
    IsQuasiconformal R.markSource := by
  let a : MarkedStructure S := ⟨R.carrier, R.markTarget, hT⟩
  let J := R.markSource.symm.trans b.marking
  let G : R.carrier → R.carrier := R.markTarget ∘ f.totalize ∘ R.markSource.symm
  let F := pbMap f a b
  let U := R.markSource.symm ⁻¹' regDomain f A
  have hU : IsOpen U := (isOpen_regDomain hf hA.isClosed).preimage
    R.markSource.symm.continuous
  have hGc (x : R.carrier) (hx : x ∈ U) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G x := by
    have ho := R.markSource.isOpenMap (f.source : Set S) f.source.isOpen
    exact R.holomorphic.mdifferentiableAt (ho.mem_nhds
      ⟨R.markSource.symm x, hx.1, R.markSource.apply_symm_apply x⟩)
  have hcomm (y : R.carrier) : F (J y) = G y := by
    change a.marking (f.totalize (b.marking.symm (b.marking (R.markSource.symm y)))) =
      a.marking (f.totalize (R.markSource.symm y))
    rw [b.marking.symm_apply_apply]
  have hjU (y : R.carrier) (hy : y ∈ U) : J y ∈ pbDomain f A b := by
    change b.marking.symm (b.marking (R.markSource.symm y)) ∈ regDomain f A
    rw [b.marking.symm_apply_apply]
    exact hy
  have hJdiff (y : R.carrier) (hy : y ∈ U) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) J y := by
    obtain ⟨s, hs, hi⟩ :=
      exists_localInverse_pbMap hf hA.isClosed hSing hb (J y) (hjU y hy)
    rw [show pbMap f a b (J y) = G y from hcomm y] at hs
    have heq : J =ᶠ[𝓝 y] s ∘ G := by
      filter_upwards [J.continuous.continuousAt.eventually hi] with z hz
      change J z = s (G z)
      rw [← hcomm z]
      exact hz.symm
    exact (hs.comp y (hGc y hy)).congr_of_eventuallyEq heq
  have hc := countable_source_inter_preimage_of_isOpenMap hA.countable hOpen hb
  have hExc : Uᶜ.Countable := by
    refine ((hW.union hc).image R.markSource).mono ?_
    intro x hx
    refine ⟨R.markSource.symm x, ?_, R.markSource.apply_symm_apply x⟩
    change R.markSource.symm x ∉ (f.source : Set S) ∩ f.totalize ⁻¹' Aᶜ at hx
    by_cases hw : R.markSource.symm x ∈ (f.source : Set S)
    · exact Or.inr ⟨hw, of_not_not (fun ha => hx ⟨hw, ha⟩)⟩
    · exact Or.inl hw
  have hJ : IsKQuasiconformal 1 J := by
    apply isKQuasiconformal_of_local_off_countable le_rfl J hExc
    intro y z hz hzU
    let e := chartAt ℂ y
    let e' := chartAt ℂ (J y)
    let O := localDomain J y ∩ e.symm ⁻¹' U
    have hO : IsOpen O := by
      change IsOpen ((e.target ∩ e.symm ⁻¹' (J ⁻¹' e'.source)) ∩ e.symm ⁻¹' U)
      rw [inter_assoc, ← preimage_inter]
      exact e.isOpen_inter_preimage_symm
        ((e'.open_source.preimage J.continuous).inter hU)
    have hconf := isConformalOnto_chartExpr (φ := J) (S := U) hJdiff J.injective.injOn
      (IsManifold.chart_mem_maximalAtlas y) (IsManifold.chart_mem_maximalAtlas (J y))
    exact ⟨O, hO, ⟨hz, of_not_not hzU⟩, inter_subset_left, isKQC_one_of_conformal hO hconf⟩
  have hv := b.isQuasiconformal.trans (IsQuasiconformal.symm ⟨1, hJ⟩)
  have he : b.marking.trans J.symm = R.markSource := by
    ext x
    exact congrArg R.markSource (b.marking.symm_apply_apply x)
  rwa [he] at hv

/-- Once its target marking is quasiconformal, a topological realisation
of a one-puncture map has a quasiconformal source marking as well. Compare
it with the marked pullback of the target structure. The comparison is
holomorphic on the regular domain and extends quasiconformally across the
countable set of marked fibres and the omitted point. -/
theorem TopologicalHolomorphicRealisation.source_quasiconformal
    {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ) ω S] {f : LocalMap S} {A : Set S} (R : TopologicalHolomorphicRealisation f A)
    (h : PullbackHyp A f) (hW : ((f.source : Set S)ᶜ : Set S).Countable)
    (hT : IsQuasiconformal R.markTarget) : IsQuasiconformal R.markSource := by
  let a : MarkedStructure S := ⟨R.carrier, R.markTarget, hT⟩
  obtain ⟨b, hb⟩ := h.exists_isMarkedPullback a
  exact R.source_quasiconformal_of_markedPullback h.continuous h.isOpenMap h.finite
    h.singularValues hW hT hb

/-- Use the original homeomorphic markings as a quasiconformal realisation
after verifying the target marking. The change forgets no part of its
holomorphic expression. -/
def TopologicalHolomorphicRealisation.toQuasiconformal
    {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ) ω S] {f : LocalMap S} {A : Set S} (R : TopologicalHolomorphicRealisation f A)
    (h : PullbackHyp A f) (hW : ((f.source : Set S)ᶜ : Set S).Countable)
    (hT : IsQuasiconformal R.markTarget) : HolomorphicRealisation f A where
  carrier := R.carrier
  markTarget := R.markTarget
  markSource := R.markSource
  markTarget_qc := hT
  markSource_qc := R.source_quasiconformal h hW hT
  isotopic := R.isotopic
  holomorphic := R.holomorphic
  conformal := by
    obtain ⟨K, hK⟩ := R.source_quasiconformal h hW hT
    exact hK.conformalAEOn_countable hW

end Thurston
