module

public import Thurston.Levy.EssentialCapAncestors
public import Thurston.Levy.CapChainDisjointness
public import Thurston.Levy.MarkedCapCycle
public import Thurston.Obstruction.CylinderDescendants

@[expose] public section

/-! # Lévy extraction from actual placed caps -/

open Set Function SurfaceDynamics LiZhongQC
open scoped ContDiff Manifold
noncomputable section
namespace Thurston

/-- The terminal essential cap determines a chain of essential
ancestors. Their base disjointness and exact order and degree bounds
give the required degree-one cycle in the original marking. -/
theorem hasLevyCycle_of_essential_terminal_cap
    {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
    [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    {f : LocalMap S} {A : Finset S} {g r D : ℕ}
    (hg : HasGenus S g) (hex : ¬ IsExceptionalType g A.card 0)
    (hf : Continuous f.map) (hs : f.singularValues ⊆ (A : Set S))
    (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    (hPack : CurveClassPackingBound A r)
    (M : ℕ → MarkedStructure S)
    (hM : IsPullbackChain f M (r * (1 + Nat.log 2 D)))
    (p : ∀ j, puncturedOpens ((M j).markImage A))
    (γ : ℕ → C(Circle, puncturedOpens A)) (d : ℕ → ℕ) (m : ℕ → ℤ) :
    let N := r * (1 + Nat.log 2 D)
    (∀ j ≤ N, IsSimpleLoop (γ j)) →
    (IsEssentialLoop (γ N) ∧ ¬ IsPeripheralLoop A (γ N)) →
    (∀ j ≤ N, loopInt (γ j) (γ 0) = 0) →
    (∀ j < N, ∃ L : ClosedCircleLift (f.regularIterateMap (A : Set S) 1) (γ j),
      (regularDomainInclusion hA 1).comp L.loop = γ (j + 1) ∧ L.degree = d j) →
    (∀ j ≤ N, -1 ≤ m j) →
    (∀ j < N, m (j + 1) + 2 = (d j : ℤ) * (m j + 2)) →
    m N + 2 ≤ D → HasLevyCycle hA := by
  intro N hSimple hTerm hBase hLift hSimplePole hRec hBound
  have hEss := essential_ancestors_of_marked_cap_lifts hg hex hf hs hA hM p γ
    (fun j hj => (hLift j hj).imp fun _ h => h.1) hTerm
  let β (j : ℕ) : CurveRep A :=
    ⟨γ (min j N), hSimple _ (min_le_right _ _),
      (hEss _ (min_le_right _ _)).1, (hEss _ (min_le_right _ _)).2⟩
  have hβ (j) (hj : j ≤ N) : (β j).loop = γ j := by
    change γ (min j N) = γ j
    rw [min_eq_left hj]
  have hCover := f.isCoveringMap_regularIterateMap A.finite_toSet hf hs hA 1
  have hL (j : ℕ) (hj : j < N) : ∃ L : GeometricLiftsInClass hA 1 (β (j + 1)) (β j),
      L.1.choose.degree = d j := by
    have hLift' := hLift j hj
    rw [← hβ j hj.le, ← hβ (j + 1) hj] at hLift'
    obtain ⟨L, hΓ, hd⟩ := hLift'
    let C : ClosedCircleLiftImage _ (β j).loop := ⟨range L.loop, L, rfl⟩
    have hRanges : range C.choose.loop = range L.loop := C.range_choose
    have hHom := ClosedCircleLift.homotopic_of_range_eq hCover (β j).simple hRanges
    have h' := (ContinuousMap.Homotopic.refl (regularDomainInclusion hA 1)).comp hHom
    refine ⟨⟨C, Or.inl (hΓ ▸ h'.symm)⟩, ?_⟩
    exact (ClosedCircleLift.degree_eq_of_range_eq hCover (β j).simple hRanges).trans hd
  have hDis := loopInt_eq_zero_of_marked_cap_chain hA hf hs β
    (fun j hj => by obtain ⟨L, _⟩ := hL j hj; exact ⟨L⟩)
    (fun j hj => by rw [hβ j hj, hβ 0 (Nat.zero_le _)]; exact hBase j hj)
  apply hasLevyCycle_of_ordered_cap_lifts hA β d m hPack ?_ hL ?_ ?_ hRec hBound
  · intro i j
    change loopInt (γ (min i N)) (γ (min j N)) = 0
    rw [← hβ _ (min_le_right _ _), ← hβ _ (min_le_right _ _)]
    exact hDis _ (min_le_right _ _) _ (min_le_right _ _)
  · intro j hj
    obtain ⟨L, _, hd⟩ := hLift j hj
    rw [← hd]
    exact L.degree_pos
  · intro j hj
    linarith [hSimplePole j hj]

end Thurston

