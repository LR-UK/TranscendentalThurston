module

public import Thurston.PartialMap.MarkedPeripheralLift
public import Thurston.Teichmuller.DescentDischarge

@[expose] public section

/-! # Essentiality propagates back along the actual cap chain -/

open Set Function Topology SurfaceDynamics LiZhongQC
open scoped Manifold ContDiff
noncomputable section
namespace Thurston

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  {f : LocalMap S} {A : Finset S} {g : ℕ}

/-- Every cap below an essential terminal cap is essential in the
original marking. This is the actual covering-lift implication,
with the analytic filling in the corresponding marked structure. -/
theorem essential_ancestors_of_marked_cap_lifts
    (hg : HasGenus S g) (hex : ¬ IsExceptionalType g A.card 0)
    (hf : Continuous f.map) (hs : f.singularValues ⊆ (A : Set S))
    (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    {M : ℕ → MarkedStructure S} {k : ℕ} (hc : IsPullbackChain f M k)
    (p : ∀ j, puncturedOpens ((M j).markImage A))
    (γ : ℕ → C(Circle, puncturedOpens A))
    (hLift : ∀ j < k, ∃ L : ClosedCircleLift (f.regularIterateMap (A : Set S) 1) (γ j),
      (regularDomainInclusion hA 1).comp L.loop = γ (j + 1))
    (hTerm : IsEssentialLoop (γ k) ∧ ¬ IsPeripheralLoop A (γ k)) :
    ∀ j ≤ k, IsEssentialLoop (γ j) ∧ ¬ IsPeripheralLoop A (γ j) := by
  have hStep (j : ℕ) (hj : j < k)
      (hNext : IsEssentialLoop (γ (j + 1)) ∧ ¬ IsPeripheralLoop A (γ (j + 1))) :
      IsEssentialLoop (γ j) ∧ ¬ IsPeripheralLoop A (γ j) := by
    have hChain : IsPullbackChain f (fun l => M (j + l)) 1 := fun l hl => by
      have h : l = 0 := by omega
      subst l
      exact hc j hj
    obtain ⟨π, hπ⟩ := (M (j + 1)).exists_isHoloDiscCover_image hg hex A rfl
    have hπ' : MS.IsHoloDiscCover ((M (j + 1)).markImage A : Set _) π := by
      simpa only [MarkedStructure.markImage, Finset.coe_image] using hπ
    obtain ⟨L, hL⟩ := hLift j hj
    have hBad (h : ¬ IsEssentialLoop (γ j) ∨ IsPeripheralLoop A (γ j)) : False := by
      have h' := not_essential_or_peripheral_of_regularIterateLift_of_markedChain hf hs hA hChain
        (p j) hπ' L h
      rw [hL] at h'
      exact h'.elim (fun hn => hn hNext.1) hNext.2
    exact ⟨not_not.1 (fun hn => hBad (Or.inl hn)), fun hp => hBad (Or.inr hp)⟩
  have hByDistance (d : ℕ) : ∀ j, j + d = k →
      IsEssentialLoop (γ j) ∧ ¬ IsPeripheralLoop A (γ j) := by
    induction d with
    | zero =>
      intro j hj
      have h : j = k := by omega
      exact h.symm ▸ hTerm
    | succ d ih =>
      intro j hj
      exact hStep j (by omega) (ih (j + 1) (by omega))
  intro j hj
  exact hByDistance (k - j) j (by omega)

end Thurston