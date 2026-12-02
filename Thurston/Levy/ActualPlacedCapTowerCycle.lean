module

public import Thurston.Levy.ActualCapLevyExtraction
public import Thurston.Levy.StableTowerIndices

@[expose] public section

/-! # Extracting the Lévy chain from the simultaneous marked cap families -/

open Set Filter Function Topology SurfaceDynamics LiZhongQC
open scoped ContDiff Manifold
noncomputable section
namespace Thurston

/-- A terminal cap and the simultaneous bounds on the placed cap
families select one time and then its actual degree-one cycle. -/
theorem hasLevyCycle_of_eventual_placed_cap_tower
    {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
    [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    {f : LocalMap S} {A : Finset S} {g r D : ℕ}
    (hg : HasGenus S g) (hex : ¬ IsExceptionalType g A.card 0)
    (hf : Continuous f.map) (hs : f.singularValues ⊆ (A : Set S))
    (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    (hPack : CurveClassPackingBound A r)
    (M : ℕ → ℕ → MarkedStructure S) (p : ∀ n j, puncturedOpens ((M n j).markImage A)) :
    let N := r * (1 + Nat.log 2 D)
    ∀ (I : Fin (N + 1) → Type*) (κ : ∀ j : Fin N, I j.succ → I j.castSucc)
      (m : ∀ j, I j → ℤ) (d : ∀ j : Fin N, I j.succ → ℕ)
      (γ : (n : ℕ) → (j : Fin (N + 1)) → I j → C(Circle, puncturedOpens A)),
      (∀ n, IsPullbackChain f (M n) N) →
      (∀ᶠ n in atTop, ∀ j i, IsSimpleLoop (γ n j i)) →
      (∀ᶠ n in atTop, ∃ i, IsEssentialLoop (γ n (Fin.last N) i) ∧
        ¬ IsPeripheralLoop A (γ n (Fin.last N) i) ∧ m (Fin.last N) i + 2 ≤ D) →
      (∀ᶠ n in atTop, ∀ j i i₀, IsEssentialLoop (γ n j i) → ¬ IsPeripheralLoop A (γ n j i) →
        loopInt (γ n j i) (γ n 0 i₀) = 0) →
      (∀ᶠ n in atTop, ∀ (j : Fin N) (i : I j.succ),
        ∃ L : ClosedCircleLift (f.regularIterateMap (A : Set S) 1) (γ n j.castSucc (κ j i)),
          (regularDomainInclusion hA 1).comp L.loop = γ n j.succ i ∧ L.degree = d j i) →
      (∀ j i, -1 ≤ m j i) →
      (∀ (j : Fin N) (i : I j.succ), m j.succ i + 2 = (d j i : ℤ) * (m j.castSucc (κ j i) + 2)) →
      HasLevyCycle hA := by
  intro N I κ m d γ hM hSimple hTerminal hDisjoint hLift hOrder hRec
  obtain ⟨n, hS, ⟨iTop, hEsc, hPer, hBound⟩, hDis, hL⟩ :=
    (hSimple.and (hTerminal.and (hDisjoint.and hLift))).exists
  obtain ⟨i, hi, hAncestors⟩ := exists_cap_ancestor_indices κ iTop
  let L (j : ℕ) : Fin (N + 1) := ⟨min j N, Nat.lt_succ_of_le (min_le_right _ _)⟩
  let β (j : ℕ) := γ n (L j) (i (L j))
  let m' (j : ℕ) := m (L j) (i (L j))
  let d' (j : ℕ) := if hj : j < N then d ⟨j, hj⟩ (i (⟨j, hj⟩ : Fin N).succ) else 1
  have hLast : L N = Fin.last N := Fin.ext (min_self _)
  have hβTop : β N = γ n (Fin.last N) iTop := by
    unfold β
    rw [hLast, hi]
  have hmTop : m' N = m (Fin.last N) iTop := by
    unfold m'
    rw [hLast, hi]
  have hL0 : L 0 = 0 := Fin.ext (zero_min _)
  have β0 : β 0 = γ n 0 (i 0) := by unfold β; rw [hL0]
  have hAdj (j : ℕ) (hj : j < N) :
      L j = (⟨j, hj⟩ : Fin N).castSucc ∧ L (j + 1) = (⟨j, hj⟩ : Fin N).succ :=
    ⟨Fin.ext (min_eq_left hj.le), Fin.ext (min_eq_left hj)⟩
  have hLift' (j : ℕ) (hj : j < N) :
      ∃ K : ClosedCircleLift (f.regularIterateMap (A : Set S) 1) (β j),
        (regularDomainInclusion hA 1).comp K.loop = β (j + 1) ∧ K.degree = d' j := by
    obtain ⟨h₀, h₁⟩ := hAdj j hj
    unfold β d'
    rw [h₀, h₁, dif_pos hj, hAncestors ⟨j, hj⟩]
    exact hL ⟨j, hj⟩ _
  have hTerminal' : IsEssentialLoop (β N) ∧ ¬ IsPeripheralLoop A (β N) := by
    rw [hβTop]
    exact ⟨hEsc, hPer⟩
  have hEss := essential_ancestors_of_marked_cap_lifts hg hex hf hs hA (hM n) (p n) β
    (fun j hj => (hLift' j hj).imp fun _ h => h.1) hTerminal'
  apply hasLevyCycle_of_essential_terminal_cap hg hex hf hs hA hPack (M n) (hM n) (p n) β d' m'
  · intro j _
    exact hS (L j) (i (L j))
  · exact hTerminal'
  · intro j hj
    rw [β0]
    exact hDis (L j) (i (L j)) (i 0) (hEss j hj).1 (hEss j hj).2
  · exact hLift'
  · intro j _
    exact hOrder (L j) (i (L j))
  · intro j hj
    obtain ⟨h₀, h₁⟩ := hAdj j hj
    unfold m' d'
    rw [h₀, h₁, dif_pos hj, hAncestors ⟨j, hj⟩]
    exact hRec ⟨j, hj⟩ _
  · rwa [hmTop]

end Thurston
