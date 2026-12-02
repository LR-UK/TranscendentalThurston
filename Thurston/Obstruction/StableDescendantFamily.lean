module

public import Thurston.Obstruction.DescendantDisjointness
public import Thurston.Obstruction.GeometricMatrixPow

@[expose] public section

/-! # Finiteness and intermediate classes of the stable cylinder family -/

open Set Function SurfaceDynamics LiZhongQC

noncomputable section

namespace Thurston

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  {f : LocalMap S} {A : Finset S}
  (hA : ∀ x : f.source, (x : S) ∈ (A : Set S) → f.map x ∈ (A : Set S))

/-- The surface packing bound in its finite-family form. In finite type this is
the classical bound `3g - 3 + p` for pairwise disjoint simple classes. -/
def CurveClassPackingBound (A : Finset S) (r : ℕ) : Prop :=
  ∀ n (c : Fin n → SimpleClass A), Injective c →
    (∀ i j, i ≠ j → (c i).int (c j) = 0) → n ≤ r

/-- A pairwise disjoint set of classes is finite under the finite packing bound. -/
theorem finite_of_pairwise_simpleClass_int_eq_zero {r : ℕ}
    (hpack : CurveClassPackingBound A r) {E : Set (SimpleClass A)}
    (hE : E.Pairwise (fun α β => α.int β = 0)) : E.Finite := by
  apply Set.finite_coe_iff.1
  by_contra! hn
  letI : Infinite E := hn
  let e : ℕ ↪ E := Infinite.natEmbedding E
  let c : Fin (r + 1) → SimpleClass A := fun i => (e i : E).1
  have hc : Injective c := Subtype.val_injective.comp (e.injective.comp Fin.val_injective)
  have hd i j (hij : i ≠ j) : (c i).int (c j) = 0 :=
    hE (e i).2 (e j).2 (fun he => hij (hc he))
  have h := hpack (r + 1) c hc hd
  omega

/-- The finite descendant family has at most the given number of classes. -/
theorem card_cylinderDescendantClasses_le {τ : Type*} (b : τ → CurveRep A) {r : ℕ}
    (hpack : CurveClassPackingBound A r)
    (hdisj : (cylinderDescendantClasses hA b).Pairwise (fun α β => α.int β = 0))
    [Fintype (cylinderDescendantClasses hA b)] :
    Fintype.card (cylinderDescendantClasses hA b) ≤ r := by
  let e := (Fintype.equivFin (cylinderDescendantClasses hA b)).symm
  let c := Subtype.val ∘ e
  have hc : Injective c := Subtype.val_injective.comp e.injective
  exact hpack _ c hc (fun i j h => hdisj (e i).2 (e j).2 (fun he => h (hc he)))

local notation "p" k => f.regularIterateMap (A : Set S) k
local notation "incl" k => regularDomainInclusion hA k

/-- The necessity of an essential nonperipheral intermediate class, together
with closure under lifts, supplies the exact hypothesis for the matrix powers. -/
theorem representsIntermediateLifts_cylinderDescendantRep {τ : Type*} (b : τ → CurveRep A)
    (hf : Continuous f.map) (hsing : f.singularValues ⊆ (A : Set S))
    (hrel : PreservesInessentialOrPeripheralLifts hA) :
    RepresentsIntermediateLifts hA (cylinderDescendantRep hA b) := by
  intro n hn i j C K hK
  let c := cylinderDescendantRep hA b
  have he : IsEssentialLoop ((incl n).comp C.choose.loop) := by
    by_contra! he
    rcases hrel 1 K.choose (Or.inl he) with h | h
    · exact h (hK.essential_iff.2 (c i).essential)
    · exact (c i).nonperipheral (hK.peripheral_iff.1 h)
  have hn' : ¬ IsPeripheralLoop A ((incl n).comp C.choose.loop) := by
    intro hn'
    rcases hrel 1 K.choose (Or.inr hn') with h | h
    · exact h (hK.essential_iff.2 (c i).essential)
    · exact (c i).nonperipheral (hK.peripheral_iff.1 h)
  let γ : CurveRep A := ⟨(incl n).comp C.choose.loop,
    (inclusion_injective (f.regularIterateDomain_subset_compl hA n)).comp C.choose.simple, he, hn'⟩
  let L : GeometricLiftsInClass hA n γ (c j) := ⟨C, UnorientedHomotopic.refl γ.loop⟩
  have hdesc := j.2.choose_spec.2.of_lift hA hf hsing L
  let a : cylinderDescendantClasses hA b := ⟨Quotient.mk _ γ, γ, rfl, hdesc⟩
  exact ⟨a, Quotient.exact (class_cylinderDescendantRep hA b a).symm⟩

end Thurston
