module

public import Thurston.Obstruction.GeometricMatrixPow

@[expose] public section

/-! # From the actual cylinder lift weights to the vector of original moduli -/

open Function SurfaceDynamics LiZhongQC
open scoped ENNReal

noncomputable section

namespace Thurston

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  {f : LocalMap S} {A : Finset S}
  (hA : ∀ x : f.source, (x : S) ∈ (A : Set S) → f.map x ∈ (A : Set S))

/-- A change of simple target representative preserves the geometric reciprocal-degree sum. -/
theorem exists_equiv_geometricLiftsInClass_targetHomotopy
    (hf : Continuous f.map) (hsing : f.singularValues ⊆ (A : Set S))
    (k : ℕ) (α : CurveRep A) {β γ : CurveRep A}
    (hβγ : UnorientedHomotopic β.loop γ.loop) :
    ∃ E : GeometricLiftsInClass hA k α β ≃ GeometricLiftsInClass hA k α γ,
      ∀ L, (E L).1.choose.degree = L.1.choose.degree := by
  have hp := f.isCoveringMap_regularIterateMap A.finite_toSet hf hsing hA k
  obtain ⟨E, hE⟩ :=
    ClosedCircleLiftImage.exists_equiv_of_unorientedHomotopic hp β.simple γ.simple hβγ
  let J := regularDomainInclusion hA k
  have hclass C := (hE C).2.comp_target J
  refine ⟨Equiv.subtypeEquiv E (fun C => ?_), fun C => (hE C.1).1⟩
  exact ⟨fun h => (hclass C).symm.trans h, fun h => (hclass C).trans h⟩

variable {ι τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ]

/-- The modulus vector on the whole stable family, with zero on classes
which are not original cylinder cores. -/
def cylinderModulusVector (e : τ ↪ ι) (m : τ → ℝ≥0∞) (i : ι) : ℝ≥0∞ :=
  ∑ j, if e j = i then m j else 0

/-- The geometric cylinder sum at a fixed depth has the matrix-vector formula. -/
theorem tsum_geometric_cylinder_weights_eq_mulVec (hf : Continuous f.map)
    (hsing : f.singularValues ⊆ (A : Set S)) (c : ι → CurveRep A) (b : τ → CurveRep A)
    (huniq : Injective (fun i => (Quotient.mk _ (c i) : SimpleClass A)))
    (hmid : RepresentsIntermediateLifts hA c)
    (e : τ ↪ ι) (he : ∀ j, UnorientedHomotopic (b j).loop (c (e j)).loop)
    (m : τ → ℝ) (k : ℕ) (hk : 0 < k) (i : ι) :
    (∑' L : Σ j : τ, GeometricLiftsInClass hA k (c i) (b j),
      ENNReal.ofReal (m L.1 / L.2.1.choose.degree)) =
      ((thurstonMatrixExtended hA c ^ k).mulVec
        (cylinderModulusVector e (fun j => ENNReal.ofReal (m j)))) i := by
  let T := thurstonMatrixExtended hA c ^ k
  let v := fun j => ENNReal.ofReal (m j)
  have hweight j : (∑' L : GeometricLiftsInClass hA k (c i) (b j),
      ENNReal.ofReal (m j / L.1.choose.degree)) = T i (e j) * v j := by
    obtain ⟨P, hP⟩ := exists_equiv_geometricLiftsInClass_targetHomotopy hA hf hsing
      k (c i) (he j)
    have hform (L : GeometricLiftsInClass hA k (c i) (b j)) :
        ENNReal.ofReal (m j / L.1.choose.degree) =
          ((P L).1.choose.degree : ℝ≥0∞)⁻¹ * v j := by
      rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast L.1.choose.degree_pos), ENNReal.ofReal_natCast,
        div_eq_mul_inv, hP, mul_comm]
    simp_rw [hform]
    have hsum := P.tsum_eq (fun L : GeometricLiftsInClass hA k (c i) (c (e j)) =>
      ((L.1.choose.degree : ℕ) : ℝ≥0∞)⁻¹ * v j)
    rw [hsum, ENNReal.tsum_mul_right]
    change thurstonIterateMatrixExtended hA c k i (e j) * v j = _
    rw [thurstonIterateMatrixExtended_eq_pow hA c hf hsing huniq hmid k hk]
  rw [tsum_sigma', tsum_fintype]
  simp_rw [hweight]
  change (∑ j, T i (e j) * v j) = ∑ a, T i a * (∑ j, if e j = a then v j else 0)
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [mul_ite]

/-- When the extended matrix entries are finite, the weighted formula also holds
in the real matrix and vector used in the spectral-radius argument. -/
theorem toReal_geometric_cylinder_weights_eq_mulVec (hf : Continuous f.map)
    (hsing : f.singularValues ⊆ (A : Set S)) (c : ι → CurveRep A) (b : τ → CurveRep A)
    (huniq : Injective (fun i => (Quotient.mk _ (c i) : SimpleClass A)))
    (hmid : RepresentsIntermediateLifts hA c) (hfin : ∀ i j, thurstonMatrixExtended hA c i j ≠ ⊤)
    (e : τ ↪ ι) (he : ∀ j, UnorientedHomotopic (b j).loop (c (e j)).loop)
    (m : τ → ℝ) (k : ℕ) (hk : 0 < k) (i : ι) :
    (∑' L : Σ j : τ, GeometricLiftsInClass hA k (c i) (b j),
      ENNReal.ofReal (m L.1 / L.2.1.choose.degree)).toReal =
      ((thurstonMatrix hA c ^ k).mulVec (fun i => (cylinderModulusVector e
        (fun j => ENNReal.ofReal (m j)) i).toReal)) i := by
  rw [tsum_geometric_cylinder_weights_eq_mulVec hA hf hsing c b huniq hmid e he m k hk i]
  let T := thurstonMatrixExtended hA c
  let v := cylinderModulusVector e (fun j => ENNReal.ofReal (m j))
  have hT := ennreal_matrix_pow_toReal T hfin k
  have hv (j : ι) : v j ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun a _ => by split <;> simp
  change (∑ a, (T ^ k) i a * v a).toReal =
    ((T.map ENNReal.toReal ^ k).mulVec (fun a => (v a).toReal)) i
  rw [ENNReal.toReal_sum (fun a _ => ENNReal.mul_ne_top (hT.1 i a) (hv a)), ← hT.2]
  simp [Matrix.mulVec, dotProduct, ENNReal.toReal_mul]

end Thurston
