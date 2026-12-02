module

public import Thurston.Analysis.PuncturedRayCoverings
public import Thurston.Analysis.PushforwardComposition

@[expose] public section

/-! # Factoring the marked composite at an intermediate pullback level -/

open Set Filter Function Topology SurfaceDynamics LiZhongQC
open scoped Manifold ContDiff
noncomputable section

namespace Thurston

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S]
  [CompactSpace S] [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  {f : LocalMap S} {A : Finset S}

/-- The entire regular domain of the punctured composite, before
restricting to the nonzero locus of a quadratic differential. -/
def puncturedCompositeDomain (f : LocalMap S) (M : ℕ → MarkedStructure S)
    (A : Finset S) (k : ℕ) : Set (puncturedOpens ((M k).markImage A)) :=
  {y | (y : (M k).carrier) ∈ compDomain f (A : Set S) M k}

/-- Splitting a marked iterate after its first n arrows gives the
same regular domain and the same holomorphic map there. The
intermediate point is unmarked by forward invariance of the marks. -/
theorem puncturedCompMap_split_on_regular_domain
    (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    (M : ℕ → MarkedStructure S) (m n : ℕ) (p₀ : puncturedOpens ((M 0).markImage A))
    (pₘ : puncturedOpens ((M m).markImage A)) :
    let G := puncturedCompMap f (fun k => M (m + k)) A n pₘ
    let H := puncturedCompMap f M A m p₀
    let P := puncturedCompMap f M A (m + n) p₀
    let V := puncturedCompositeDomain f M A (m + n)
    let D := puncturedCompositeDomain f (fun k => M (m + k)) A n
    let E := puncturedCompositeDomain f M A m
    V = D ∩ G ⁻¹' E ∧ EqOn P (H ∘ G) V := by
  intro G H P V D E
  let u (y : puncturedOpens ((M (m + n)).markImage A)) := (M (m + n)).marking.symm (y : (M (m + n)).carrier)
  have hG (y : puncturedOpens ((M (m + n)).markImage A)) (hy : y ∈ D) :
      (G y : (M m).carrier) = (M m).marking (f.totalize^[n] (u y)) := by
    exact compMapU_val (compMap_mem_markedPunctured (fun k => M (m + k)) n hy)
  have hH (y : puncturedOpens ((M m).markImage A)) (hy : y ∈ E) :
      (H y : (M 0).carrier) = (M 0).marking (f.totalize^[m] ((M m).marking.symm (y : (M m).carrier))) := by
    exact compMapU_val (compMap_mem_markedPunctured M m hy)
  have hP (y : puncturedOpens ((M (m + n)).markImage A)) (hy : y ∈ V) :
      (P y : (M 0).carrier) = (M 0).marking (f.totalize^[m + n] (u y)) := by
    exact compMapU_val (compMap_mem_markedPunctured M (m + n) hy)
  have hSum (x : S) : f.totalize^[m + n] x = f.totalize^[m] (f.totalize^[n] x) := by
    rw [Nat.add_comm m n, f.totalize_iterate_add]
  have hV : V = D ∩ G ⁻¹' E := by
    ext y
    constructor
    · intro hy
      have hyDom : u y ∈ f.iterateDomain (n + m) := by
        rw [Nat.add_comm n m]
        exact hy.1
      obtain ⟨hd, he⟩ := f.mem_iterateDomain_add.1 hyDom
      have hEnd : f.totalize^[m] (f.totalize^[n] (u y)) ∉ A := by rw [← hSum]; exact hy.2
      have hInter : f.totalize^[n] (u y) ∉ (A : Set S) :=
        f.not_mem_of_totalize_iterate_not_mem hA he hEnd
      have hyD : y ∈ D := ⟨hd, hInter⟩
      refine ⟨hyD, ?_⟩
      change (M m).marking.symm (G y : (M m).carrier) ∈
        {x | x ∈ f.iterateDomain m ∧ f.totalize^[m] x ∉ (A : Set S)}
      rw [hG y hyD, (M m).marking.symm_apply_apply]
      exact ⟨he, hEnd⟩
    · intro hy
      have he : f.totalize^[n] (u y) ∈ f.iterateDomain m ∧
          f.totalize^[m] (f.totalize^[n] (u y)) ∉ (A : Set S) := by
        have he := hy.2
        change (M m).marking.symm (G y : (M m).carrier) ∈
          {x | x ∈ f.iterateDomain m ∧ f.totalize^[m] x ∉ (A : Set S)} at he
        rwa [hG y hy.1, (M m).marking.symm_apply_apply] at he
      refine ⟨?_, ?_⟩
      · change u y ∈ f.iterateDomain (m + n)
        rw [Nat.add_comm m n]
        exact f.mem_iterateDomain_add.2 ⟨hy.1.1, he.1⟩
      · change f.totalize^[m + n] (u y) ∉ A
        rw [hSum]
        exact he.2
  refine ⟨hV, fun y hy => ?_⟩
  have hyDE : y ∈ D ∩ G ⁻¹' E := hV ▸ hy
  apply Subtype.ext
  change (P y : (M 0).carrier) = (H (G y) : (M 0).carrier)
  rw [hP y hy, hH (G y) hyDE.2, hG y hyDE.1, (M m).marking.symm_apply_apply, hSum]

end Thurston

