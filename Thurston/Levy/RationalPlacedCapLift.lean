module

public import Thurston.Levy.WholeCoreCover
public import Thurston.PartialMap.ClosedLiftHomotopy
public import Thurston.PartialMap.CircleLiftComponent
public import Thurston.Cylinder.CoreDegree

@[expose] public section

/-! # The degree-one inverse cap occurs among the placed upper boundaries -/

open Set Function Topology
noncomputable section
namespace Thurston

/-- When the intermediate core generates all monodromy, every actual
degree-one lift of one of its boundaries is itself a placed upper boundary.
Its orientation and degree agree with those of the given inverse branch. -/
theorem exists_degree_one_boundary_of_whole_core
    {P B E X I : Type*} [TopologicalSpace P] [TopologicalSpace B] [PathConnectedSpace B]
    [TopologicalSpace E] [T2Space E] [PathConnectedSpace E] [TopologicalSpace X] [T2Space X]
    {p : P → B} {q : E → X} (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    {g : C(P, E)} {f : C(B, X)} (hgf : q ∘ g = f ∘ p)
    {b : B} (e : p ⁻¹' {b}) (hπ : Surjective (FundamentalGroup.map f b))
    (β : C(Circle, X)) (hβ : Injective β) (hβCore : range β ⊆ range f)
    (L : ClosedCircleLift q β) (hL : L.degree = 1)
    (upper : I → ClosedCircleLift q β)
    (hBoundary : ∀ x : P, q (g x) ∈ range β → g x ∈ ⋃ i, range (upper i).loop) :
    ∃ i, (upper i).degree = 1 ∧ (upper i).loop = L.loop := by
  have hProjL (z : Circle) : q (L.loop z) = β z := by
    simpa [hL, circlePower] using L.projection z
  have hBase : q (L.loop 1) ∈ range β := ⟨1, (hProjL 1).symm⟩
  have hAll := range_eq_preimage_range_of_surjective_fundamentalGroup hp hq hgf e hπ
  have hxPre : L.loop 1 ∈ q ⁻¹' range f := hβCore hBase
  have hx : L.loop 1 ∈ range g := hAll.symm ▸ hxPre
  obtain ⟨x, hx⟩ := hx
  have hxβ : q (g x) ∈ range β := hx.symm ▸ hBase
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hBoundary x hxβ)
  let H := upper i
  have hm : L.loop 1 ∈ range H.loop := hx ▸ hi
  have hLR := range_eq_connectedComponentIn_of_simple_power hq L.degree_pos hβ L.projection
  have hHR := range_eq_connectedComponentIn_of_simple_power hq H.degree_pos hβ H.projection
  have hEq : range H.loop = range L.loop :=
    hHR.trans ((connectedComponentIn_eq (hHR ▸ hm)).trans hLR.symm)
  obtain ⟨t, ht⟩ : H.loop 1 ∈ range L.loop := hEq ▸ mem_range_self (f := H.loop) 1
  have hHt : q (H.loop 1) = β 1 := by simpa [circlePower] using H.projection 1
  have ht₁ : t = 1 := hβ ((hProjL t).symm.trans ((congrArg q ht).trans hHt))
  have hPoint : H.loop 1 = L.loop 1 := ht.symm.trans (congrArg L.loop ht₁)
  let zH : q ⁻¹' {β 1} := ⟨H.loop 1, hHt⟩
  let zL : q ⁻¹' {β 1} := ⟨L.loop 1, hProjL 1⟩
  let γ : FundamentalGroup X (β 1) := .of (Path.Homotopic.Quotient.mk
    (⟨β.comp TauCeti.unitToCircle, by simp, by simp⟩ : Path (β 1) (β 1)))
  have hD₁ : hq.closedLiftDegree γ zH = H.degree :=
    closedLiftDegree_eq_of_simple_power hq H.degree_pos H.simple H.projection
  have hD₂ : hq.closedLiftDegree γ zL = L.degree :=
    closedLiftDegree_eq_of_simple_power hq L.degree_pos L.simple L.projection
  have hD : H.degree = 1 :=
    hD₁.symm.trans ((congrArg (hq.closedLiftDegree γ) (Subtype.ext hPoint)).trans (hD₂.trans hL))
  have hProjH (z : Circle) : q (H.loop z) = β z := by
    simpa [hD, circlePower] using H.projection z
  have hProj : q ∘ H.loop = q ∘ L.loop :=
    funext fun z => (hProjH z).trans (hProjL z).symm
  exact ⟨i, hD, ContinuousMap.ext (congrFun
    (hq.eq_of_comp_eq H.loop.continuous L.loop.continuous hProj 1 hPoint))⟩

end Thurston