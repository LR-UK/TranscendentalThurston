module

public import Thurston.Levy.LimitingCoverFibre
public import TauCeti.Topology.Covering.Countable
public import Mathlib.Analysis.Convex.Contractible

@[expose] public section

/-! # The covering-space hypotheses of the smooth stable component -/

open Set Function Topology TauCeti TauCeti.UniversalCover
noncomputable section
namespace Thurston

/-- Preferred complex charts supply simply connected neighbourhoods. -/
theorem semilocallySimplyConnectedSpace_complex_surface
    (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] : SemilocallySimplyConnectedSpace X := by
  apply SemilocallySimplyConnectedSpace.of_forall_exists_mem_nhds_isSimplyConnected
  intro x
  let e := chartAt ℂ x
  have hx := mem_chart_source ℂ x
  obtain ⟨r, hr, hB⟩ := Metric.isOpen_iff.1 e.open_target (e x) (e.map_source hx)
  let B := Metric.ball (e x) r
  let : ContractibleSpace B := (convex_ball (e x) r).contractibleSpace ⟨e x, Metric.mem_ball_self hr⟩
  let H := e.symm.toPartialHomeomorph.homeomorphOfImageSubsetSource hB rfl
  refine ⟨e.symm '' B, ?_, H.symm.toHomotopyEquiv.simplyConnectedSpace⟩
  simpa only [e.left_inv hx] using
    e.symm.image_mem_nhds (e.map_source hx) (Metric.ball_mem_nhds (e x) hr)

/-- The regular charts of a second-countable connected surface have
only countably many based closed-lift tests, since its universal
cover is a connected second-countable cover. -/
theorem countable_fundamentalGroup_of_secondCountable_covering_space
    {X : Type*} [TopologicalSpace X] [PathConnectedSpace X] [SecondCountableTopology X]
    [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] (x : X) :
    Countable (FundamentalGroup X x) := by
  let H : Subgroup (FundamentalGroup X x) := ⊥
  let G := subgroupQuotientProj x H
  have : Countable (G ⁻¹' {x}) := (isCoveringMap_subgroupQuotientProj x H).countable_fiber x
  let e := (limitingCoverFiberEquiv x H).trans (QuotientGroup.quotientBot : _ ≃* FundamentalGroup X x).toEquiv
  exact e.surjective.countable

end Thurston

