module

public import Thurston.Obstruction.GeometricMatrix
public import Thurston.PartialMap.SplitLiftImages
public import Thurston.Obstruction.ChainExpansion

@[expose] public section

/-! # The actual geometric lift counts satisfy matrix multiplication -/

open Set Function SurfaceDynamics LiZhongQC
open scoped ENNReal

noncomputable section

namespace Thurston

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  {f : LocalMap S} {A : Finset S}
  (hA : ∀ x : f.source, (x : S) ∈ (A : Set S) → f.map x ∈ (A : Set S))

local notation "p" k => f.regularIterateMap (A : Set S) k
local notation "incl" k => regularDomainInclusion hA k

/-- Lift counts at arbitrary depth, with the same weights as in the geometric one-step matrix. -/
def thurstonIterateMatrixExtended {ι : Type*} (c : ι → CurveRep A) (k : ℕ) : Matrix ι ι ℝ≥0∞ :=
  fun i j => ∑' L : GeometricLiftsInClass hA k (c i) (c j), ((L.1.choose.degree : ℕ) : ℝ≥0∞)⁻¹

/-- For each intermediate class, the two constituent geometric lift choices
determine the longer lift. Each longer lift has exactly one such pair of choices. -/
theorem exists_equiv_geometricLiftsInClass_add (hf : Continuous f.map)
    (hsing : f.singularValues ⊆ (A : Set S))
    {ι : Type*} (c : ι → CurveRep A)
    (huniq : Injective (fun i => (Quotient.mk _ (c i) : SimpleClass A)))
    (m n : ℕ) (i j : ι)
    (hmid : ∀ (C : ClosedCircleLiftImage (p n) (c j).loop)
      (K : ClosedCircleLiftImage (p m) ((incl n).comp C.choose.loop)),
      UnorientedHomotopic ((incl m).comp K.choose.loop) (c i).loop →
      ∃ a, UnorientedHomotopic ((incl n).comp C.choose.loop) (c a).loop) :
    ∃ e : (Σ a : ι, GeometricLiftsInClass hA n (c a) (c j) ×
      GeometricLiftsInClass hA m (c i) (c a)) ≃
      GeometricLiftsInClass hA (m + n) (c i) (c j),
      ∀ w, (e w).1.choose.degree = w.2.2.1.choose.degree * w.2.1.1.choose.degree := by
  let B (a : ι) := GeometricLiftsInClass hA n (c a) (c j)
  let U (a : ι) := GeometricLiftsInClass hA m (c i) (c a)
  let V (C : ClosedCircleLiftImage (p n) (c j).loop) :=
    { K : ClosedCircleLiftImage (p m) ((incl n).comp C.choose.loop) //
      UnorientedHomotopic ((incl m).comp K.choose.loop) (c i).loop }
  have hcov : IsCoveringMap (p m) := f.isCoveringMap_regularIterateMap A.finite_toSet hf hsing hA m
  have hex (a : ι) (C : B a) :
      ∃ E : V C.1 ≃ U a, ∀ K, (E K).1.choose.degree = K.1.choose.degree := by
    have hinj : Injective ((incl n).comp C.1.choose.loop) :=
      (inclusion_injective (f.regularIterateDomain_subset_compl hA n)).comp C.1.choose.simple
    obtain ⟨E, hE⟩ := ClosedCircleLiftImage.exists_equiv_of_unorientedHomotopic
      hcov hinj (c a).simple C.2
    have hC K := ((hE K).2.comp_target (incl m))
    refine ⟨Equiv.subtypeEquiv E (fun K => ?_), ?_⟩
    · exact ⟨fun h => (hC K).symm.trans h, fun h => (hC K).trans h⟩
    · intro K
      exact (hE K.1).1
  choose E hE using hex
  obtain ⟨P, hP⟩ := exists_equiv_joinRegularImages hA m n A.finite_toSet hf hsing (c j).simple
  let L := GeometricLiftsInClass hA (m + n) (c i) (c j)
  let F : (Σ a, B a × U a) → L := fun w =>
    let K := (E w.1 w.2.1).symm w.2.2
    let q := (⟨w.2.1.1, K.1⟩ : Σ C : ClosedCircleLiftImage (p n) (c j).loop,
      ClosedCircleLiftImage (p m) ((incl n).comp C.choose.loop))
    ⟨P q, UnorientedHomotopic.trans (Or.inl (hP q).2.symm) K.2⟩
  have hF : Bijective F := by
    constructor
    · rintro ⟨a, C, K⟩ ⟨b, C', K'⟩ hh
      let W := (E a C).symm K
      let W' := (E b C').symm K'
      have he : (⟨C.1, W.1⟩ : Σ D : ClosedCircleLiftImage (p n) (c j).loop,
          ClosedCircleLiftImage (p m) ((incl n).comp D.choose.loop)) = ⟨C'.1, W'.1⟩ :=
        P.injective (congrArg Subtype.val hh)
      have hC : C.1 = C'.1 := congrArg Sigma.fst he
      have hq : (Quotient.mk _ (c a) : SimpleClass A) = Quotient.mk _ (c b) := by
        apply Quotient.sound
        exact C.2.symm.trans (hC.symm ▸ C'.2)
      obtain rfl := huniq hq
      obtain rfl : C = C' := Subtype.ext hC
      have hW : W.1 = W'.1 := eq_of_heq (Sigma.mk.inj_iff.1 he).2
      exact congrArg (fun K => (Sigma.mk a (C, K) : Σ b, B b × U b)) ((E a C).symm.injective (Subtype.ext hW))
    · intro C
      let q := P.symm C.1
      have hq : P q = C.1 := P.apply_symm_apply _
      have hc : UnorientedHomotopic ((incl (m + n)).comp (P q).choose.loop) (c i).loop :=
        hq.symm ▸ C.2
      have hk : UnorientedHomotopic ((incl m).comp q.2.choose.loop) (c i).loop :=
        UnorientedHomotopic.trans (Or.inl (hP q).2) hc
      obtain ⟨a, ha⟩ := hmid q.1 q.2 hk
      let C' : B a := ⟨q.1, ha⟩
      let K : V q.1 := ⟨q.2, hk⟩
      refine ⟨⟨a, C', E a C' K⟩, Subtype.ext ?_⟩
      change P ⟨q.1, ((E a C').symm (E a C' K)).1⟩ = C.1
      rw [(E a C').symm_apply_apply]
      exact hq
  refine ⟨Equiv.ofBijective F hF, fun w => ?_⟩
  let K := (E w.1 w.2.1).symm w.2.2
  have hK : (E w.1 w.2.1 K).1.choose.degree = K.1.choose.degree := hE w.1 w.2.1 K
  change (F w).1.choose.degree = _
  rw [show (F w).1.choose.degree = K.1.choose.degree * w.2.1.1.choose.degree from
      (hP ⟨w.2.1.1, K.1⟩).1,
    ← hK, show E w.1 w.2.1 K = w.2.2 from (E w.1 w.2.1).apply_symm_apply _]

end Thurston
