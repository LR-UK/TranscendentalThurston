module

public import Thurston.Foliation.MeasuredRayData
public import Thurston.MS.TopologicalPlaneCover
public import Thurston.Teichmuller.LZBridge2
public import TauCeti.Topology.Homotopy.Covering
public import TauCeti.Topology.Homotopy.Path

@[expose] public section

/-! # Countability of marked classes from the universal covering -/

open Set Function Topology TauCeti LiZhongQC unitInterval
open scoped ENNReal Manifold ContDiff

noncomputable section
namespace Thurston

/-- A discrete fibre of a second-countable universal cover contains
the based loop classes of the surface. -/
theorem countable_fundamentalGroup_of_cover
    {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [SecondCountableTopology E] [SimplyConnectedSpace E]
    {p : E → X} (hp : IsCoveringMap p) {x : X} (e : p ⁻¹' {x}) :
    Countable (FundamentalGroup X x) := by
  let _ : DiscreteTopology (p ⁻¹' {x}) := (hp x).discreteTopology_fiber
  let _ : Countable (p ⁻¹' {x}) := TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  exact (hp.fundamentalGroupEquivFiber e).injective.countable

/-- Change the basepoint by conjugating each representative by a
path. Equality of the resulting based classes implies equality of the
free unoriented classes. -/
theorem countable_simpleClass_of_countable_fundamentalGroup
    {S : Type*} [TopologicalSpace S] [T2Space S] {A : Finset S}
    [PathConnectedSpace (puncturedOpens A)] (x : puncturedOpens A)
    [Countable (FundamentalGroup (puncturedOpens A) x)] : Countable (SimpleClass A) := by
  let ζ (b : SimpleClass A) := b.out.loop.toBasedLoop
  let χ (b : SimpleClass A) := PathConnectedSpace.somePath x (b.out.loop 1)
  let P (b : SimpleClass A) := ((χ b).trans (ζ b)).trans (χ b).symm
  let f (b : SimpleClass A) : FundamentalGroup (puncturedOpens A) x :=
    FundamentalGroup.fromPath (.mk (P b))
  apply Function.Injective.countable (f := f)
  intro b b' hEq
  have hP : (P b).Homotopic (P b') := Path.Homotopic.Quotient.exact (by
    simpa [f] using congrArg FundamentalGroup.toPath hEq)
  have hFree (c : SimpleClass A) : Joined (P c).toCircle c.out.loop := by
    have h := (Path.joined_toCircle_iff_homotopicWith (P c) (ζ c)).2
      (Path.homotopicWith_trans_trans_symm (χ c) (ζ c))
    simpa only [ζ, ContinuousMap.toBasedLoop_toCircle] using h
  obtain ⟨H⟩ := hP
  have hJ := (Path.joined_toCircle_iff_homotopicWith (P b) (P b')).2
    ⟨⟨H.toHomotopy, fun t => by simp⟩⟩
  obtain ⟨L⟩ := (hFree b).symm.trans (hJ.trans (hFree b'))
  have hbc : b.out.loop.Homotopic b'.out.loop :=
    ⟨⟨⟨fun p : I × Circle => L p.1 p.2, by fun_prop⟩,
      fun t => congrArg (fun m : C(Circle, puncturedOpens A) => m t) L.source,
      fun t => congrArg (fun m : C(Circle, puncturedOpens A) => m t) L.target⟩⟩
  exact (Quotient.out_eq b).symm.trans ((Quotient.sound (Or.inl hbc)).trans (Quotient.out_eq b'))

/-- The marked surface of nonexceptional finite type has countably
many simple classes, using its holomorphic disc uniformisation. -/
theorem countable_simpleClass_of_nonexceptional
    {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S} {g : ℕ}
    (hg : HasGenus S g) (hex : ¬ IsExceptionalType g A.card 0) :
    Countable (SimpleClass A) := by
  obtain ⟨π, hπ⟩ := MarkedStructure.exists_isHoloDiscCover_base hg hex
  obtain ⟨p, hp, hs⟩ := hπ.exists_topological_plane_cover
  let _ : PathConnectedSpace (puncturedOpens A) := hs.pathConnectedSpace hp.continuous
  let _ : Countable (FundamentalGroup (puncturedOpens A) (p 0)) :=
    countable_fundamentalGroup_of_cover hp (⟨0, rfl⟩ : p ⁻¹' {p 0})
  exact countable_simpleClass_of_countable_fundamentalGroup (p 0)

namespace TeichM

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S} {g : ℕ}
  (hg : HasGenus S g) (hex : ¬ IsExceptionalType g A.card 0) {o : TeichM S A hg hex}

/-- The finite measured-foliation model is first countable on the
nonexceptional marked surface. -/
theorem firstCountableTopology_finiteMF_of_nonexceptional :
    FirstCountableTopology (FiniteMF o) := by
  change FirstCountableTopology {F : SimpleClass A → ℝ≥0∞ // F ∈ MF A ∧ teichNormSq o F ≠ ⊤}
  let _ : Countable (SimpleClass A) := countable_simpleClass_of_nonexceptional hg hex
  let _ : FirstCountableTopology (SimpleClass A → ℝ≥0∞) := by infer_instance
  exact TopologicalSpace.Subtype.firstCountableTopology
    {F : SimpleClass A → ℝ≥0∞ | F ∈ MF A ∧ teichNormSq o F ≠ ⊤}

end TeichM
end Thurston
