module

public import Thurston.Cylinder.OriginalCylinderFamily
public import Thurston.Topology.MarkedLoopClass
public import Thurston.Cylinder.CaseG

@[expose] public section

/-! # Choosing one horizontal parametrisation for each maximal cylinder image -/

open Set Function LiZhongQC
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S]
  [CompactSpace S] [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]

/-- Maximality of a flat cylinder is an assertion about its entire open strip image. -/
def FlatCylChart.IsMaximal {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {q : X → ℂ → ℂ} (D : FlatCylChart q) : Prop :=
  ∀ E : FlatCylChart q, D.F '' flatStrip D.w ⊆ E.F '' flatStrip E.w →
    E.F '' flatStrip E.w ⊆ D.F '' flatStrip D.w

/-- The base indexing type counts each maximal open cylinder image once. -/
def MaximalCylinderImages {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] (q : X → ℂ → ℂ) :=
  {C : Set X // ∃ D : FlatCylChart q, D.IsMaximal ∧ D.F '' flatStrip D.w = C}

/-- Choose the middle horizontal circle in one chart of each actual maximal
cylinder. The flat-disc and flat-annulus classification enter only through
essentiality and distinctness of their core classes. -/
theorem exists_originalCylinderFamily (m : MarkedStructure S) (A : Finset S)
    {q : puncturedOpens (m.markImage A) → ℂ → ℂ}
    (hess : ∀ D : FlatCylChart q, D.IsMaximal →
      IsEssentialLoop D.annulus.core ∧ ¬ IsPeripheralLoop (m.markImage A) D.annulus.core)
    (huniq : ∀ D E : FlatCylChart q, D.IsMaximal → E.IsMaximal →
      UnorientedHomotopic D.annulus.core E.annulus.core →
      D.F '' flatStrip D.w = E.F '' flatStrip E.w) :
    ∃ F : OriginalCylinderFamily m A q (MaximalCylinderImages q),
      Injective (fun j => (Quotient.mk _ (F.core j) : SimpleClass A)) := by
  let τ := MaximalCylinderImages q
  let D (j : τ) := j.2.choose
  have hD (j : τ) : (D j).IsMaximal ∧ (D j).F '' flatStrip (D j).w = j.1 := j.2.choose_spec
  let a (j : τ) := (D j).w / 2
  have ha j : a j ∈ Ioo 0 (D j).w := ⟨half_pos (D j).hw, half_lt_self (D j).hw⟩
  choose β hβi hβc hβt using fun j => (D j).exists_horizontalLoop (ha j)
  let J := m.puncturedMarking A
  let T : C(puncturedOpens A, puncturedOpens (m.markImage A)) := J
  let Ti : C(puncturedOpens (m.markImage A), puncturedOpens A) := J.symm
  let b j := Ti.comp (β j)
  have hb j : T.comp (b j) = β j := by
    apply ContinuousMap.ext
    intro z
    exact J.apply_symm_apply (β j z)
  have hβe j : IsEssentialLoop (β j) :=
    (UnorientedHomotopic.essential_iff (Or.inl (hβc j))).2 (hess (D j) (hD j).1).1
  have hβp j : ¬ IsPeripheralLoop (m.markImage A) (β j) := by
    intro hp
    exact (hess (D j) (hD j).1).2 (hp.of_homotopic (hβc j))
  have hbp j : ¬ IsPeripheralLoop A (b j) := by
    intro h
    apply hβp j
    exact IsPeriphVia.of_homeomorph J.symm m.marking.symm (fun y => rfl)
      (fun x hx => (m.mem_markImage A x).2 hx) h
  let c (j : τ) : CurveRep A :=
    ⟨b j, J.symm.injective.comp (hβi j), isEssentialLoop_comp_homeomorph J.symm (hβe j), hbp j⟩
  refine ⟨⟨D, c, a, ha, ?_, (fun j => (hD j).1), ?_, ?_⟩, ?_⟩
  · intro j t
    have ht := congrFun (congrArg DFunLike.coe (hb j)) (Circle.exp (2 * Real.pi * t))
    exact ht.trans (hβt j t)
  · intro j k hij
    apply Subtype.ext
    exact (hD j).2.symm.trans (hij.trans (hD k).2)
  · intro E hE
    let j : τ := ⟨E.F '' flatStrip E.w, E, hE, rfl⟩
    exact ⟨j, (hD j).2⟩
  · intro j k hjk
    have hc : UnorientedHomotopic (b j) (b k) := Quotient.exact hjk
    have hc' := hc.comp_target T
    rw [hb, hb] at hc'
    have hh := UnorientedHomotopic.trans (Or.inl (hβc j).symm)
      (UnorientedHomotopic.trans hc' (Or.inl (hβc k)))
    have he := huniq (D j) (D k) (hD j).1 (hD k).1 hh
    exact Subtype.ext ((hD j).2.symm.trans (he.trans (hD k).2))

end Thurston
