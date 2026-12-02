module

public import Thurston.Levy.MarkedPuncturedIterateBetween

@[expose] public section

/-! # The actual chosen sheets commute with the marked regular tower -/

open Set Function Topology SurfaceDynamics LiZhongQC
open scoped Manifold ContDiff
noncomputable section
namespace Thurston

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  {f : LocalMap S} {A : Finset S}

/-- Composing two intermediate projections gives the corresponding
longer regular iterate in exactly the same markings. -/
theorem markedPuncturedIterateBetween_comp
    (hf : Continuous f.map) (hs : f.singularValues ⊆ (A : Set S))
    (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    (M : ℕ → MarkedStructure S) {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    (markedPuncturedIterateBetween hf hs hA M hij).comp (markedPuncturedIterateBetween hf hs hA M hjk) =
      markedPuncturedIterateBetween hf hs hA M (hij.trans hjk) := by
  let E (n : ℕ) := markedPuncturedRegularIterateEquiv hf hA M n
  apply ContinuousMap.ext
  intro x
  change E i (f.regularIterateBetween (A : Set S) hij
    ((E j).symm (E j (f.regularIterateBetween (A : Set S) hjk ((E k).symm x))))) = _
  rw [(E j).symm_apply_apply]
  exact congrArg (E i) (congrFun (f.regularIterateBetween_comp (A : Set S) hij hjk) ((E k).symm x))

/-- The holomorphic intermediate projection, read in the complete
punctured surface, is the same partial composite used for the
pushforward and angular estimates. -/
theorem coe_markedPuncturedIterateBetween_add
    (hf : Continuous f.map) (hs : f.singularValues ⊆ (A : Set S))
    (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    (M : ℕ → MarkedStructure S) (i k : ℕ)
    (p₀ : puncturedOpens ((M 0).markImage A)) (pᵢ : puncturedOpens ((M i).markImage A))
    (y : puncturedCompositeOpen (A := A) hf M (i + k)) :
    (markedPuncturedIterateBetween hf hs hA M (Nat.le_add_right i k) y :
      puncturedOpens ((M i).markImage A)) =
      puncturedCompMap f (fun l => M (i + l)) A k pᵢ y := by
  let E (n : ℕ) := markedPuncturedRegularIterateEquiv hf hA M n
  let x := (E (i + k)).symm y
  have hEq : (y.1 : (M (i + k)).carrier) = (M (i + k)).marking (x : S) := by
    have h := congrArg (fun w : puncturedCompositeOpen (A := A) hf M (i + k) =>
      (w.1 : (M (i + k)).carrier)) ((E (i + k)).apply_symm_apply y)
    exact h.symm
  have hy : (y.1 : (M (i + k)).carrier) ∈ compDomain f (A : Set S) (fun l => M (i + l)) k := by
    obtain ⟨hD, -⟩ := puncturedCompMap_split_on_regular_domain hA M i k p₀ pᵢ
    have hy' : y.1 ∈ puncturedCompositeDomain f M A (i + k) := y.2
    rw [hD] at hy'
    exact hy'.1
  apply Subtype.ext
  change (M i).marking (f.regularIterateBetween (A : Set S) (Nat.le_add_right i k) x : S) =
    (compMapU f (fun l => M (i + l)) k _ pᵢ y.1 : (M i).carrier)
  rw [compMapU_val (compMap_mem_markedPunctured (fun l => M (i + l)) k hy)]
  change (M i).marking (f.totalize^[(i + k) - i] (x : S)) =
    (M i).marking (f.totalize^[k] ((M (i + k)).marking.symm (y.1 : (M (i + k)).carrier)))
  rw [hEq, (M (i + k)).marking.symm_apply_apply, Nat.add_sub_cancel_left]

end Thurston

