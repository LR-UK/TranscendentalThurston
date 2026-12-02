module

public import Thurston.Obstruction.GeometricLiftExpansion

@[expose] public section

/-! # Positive powers of the geometric Thurston matrix -/

open Function SurfaceDynamics LiZhongQC
open scoped ENNReal

noncomputable section

namespace Thurston

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  {f : LocalMap S} {A : Finset S}
  (hA : ∀ x : f.source, (x : S) ∈ (A : Set S) → f.map x ∈ (A : Set S))
  {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → CurveRep A)

local notation "p" k => f.regularIterateMap (A : Set S) k
local notation "incl" k => regularDomainInclusion hA k

/-- In the chosen family the depth-`n` closed lifts which admit an essential upper
lift are represented by the intermediate classes. -/
def RepresentsIntermediateLifts : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (i j : ι)
    (C : ClosedCircleLiftImage (p n) (c j).loop)
    (K : ClosedCircleLiftImage (p 1) ((incl n).comp C.choose.loop)),
    UnorientedHomotopic ((incl 1).comp K.choose.loop) (c i).loop →
    ∃ a, UnorientedHomotopic ((incl n).comp C.choose.loop) (c a).loop

omit [DecidableEq ι] in
/-- Once intermediate lifts lie in the family, the iterate counts satisfy the
usual recurrence. The target class is the column index. -/
theorem thurstonIterateMatrixExtended_succ_apply (hf : Continuous f.map)
    (hsing : f.singularValues ⊆ (A : Set S))
    (huniq : Injective (fun i => (Quotient.mk _ (c i) : SimpleClass A)))
    (hmid : RepresentsIntermediateLifts hA c)
    (n : ℕ) (hn : 0 < n) (i j : ι) :
    thurstonIterateMatrixExtended hA c (n + 1) i j =
      ∑ a, thurstonMatrixExtended hA c i a * thurstonIterateMatrixExtended hA c n a j := by
  obtain ⟨P, hP⟩ := exists_equiv_geometricLiftsInClass_add hA hf hsing c huniq
    1 n i j (hmid n hn i j)
  rw [Nat.add_comm n 1]
  unfold thurstonIterateMatrixExtended
  rw [← P.tsum_eq]
  change (∑' w : Σ a, GeometricLiftsInClass hA n (c a) (c j) ×
      GeometricLiftsInClass hA 1 (c i) (c a),
      ((P w).1.choose.degree : ℝ≥0∞)⁻¹) = _
  have hinv (a b : ℕ) : (((a * b : ℕ) : ℝ≥0∞))⁻¹ = (a : ℝ≥0∞)⁻¹ * (b : ℝ≥0∞)⁻¹ := by
    rw [Nat.cast_mul]
    exact ENNReal.mul_inv (Or.inr (by simp)) (Or.inl (by simp))
  simp_rw [hP, hinv]
  rw [tsum_sigma', tsum_fintype]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [tsum_prod']
  simp_rw [ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_mul_left]
  rfl

/-- At each positive depth the geometric reciprocal-degree matrix is exactly the
corresponding power of the one-step Thurston matrix. -/
theorem thurstonIterateMatrixExtended_eq_pow (hf : Continuous f.map)
    (hsing : f.singularValues ⊆ (A : Set S))
    (huniq : Injective (fun i => (Quotient.mk _ (c i) : SimpleClass A)))
    (hmid : RepresentsIntermediateLifts hA c) (k : ℕ) (hk : 0 < k) :
    thurstonIterateMatrixExtended hA c k = thurstonMatrixExtended hA c ^ k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  clear hk
  induction n with
  | zero =>
    change thurstonMatrixExtended hA c = thurstonMatrixExtended hA c ^ 1
    rw [pow_one]
  | succ n ih =>
    ext i j
    rw [thurstonIterateMatrixExtended_succ_apply hA c hf hsing huniq hmid _ (Nat.succ_pos n),
      pow_succ', Matrix.mul_apply, ih]

omit [DecidableEq ι] in
/-- A product of matrices with finite extended entries has finite entries. -/
theorem ennreal_matrix_mul_ne_top {M N : Matrix ι ι ℝ≥0∞}
    (hM : ∀ i j, M i j ≠ ⊤) (hN : ∀ i j, N i j ≠ ⊤) (i j : ι) :
    (M * N) i j ≠ ⊤ := by
  rw [Matrix.mul_apply]
  exact ENNReal.sum_ne_top.2 fun a _ => ENNReal.mul_ne_top (hM i a) (hN a j)

omit [DecidableEq ι] in
/-- Converting the finite entries of an extended matrix product to reals preserves the product. -/
theorem ennreal_matrix_mul_toReal {M N : Matrix ι ι ℝ≥0∞}
    (hM : ∀ i j, M i j ≠ ⊤) (hN : ∀ i j, N i j ≠ ⊤) :
    (M * N).map ENNReal.toReal = M.map ENNReal.toReal * N.map ENNReal.toReal := by
  ext i j
  rw [Matrix.map_apply, Matrix.mul_apply, Matrix.mul_apply,
    ENNReal.toReal_sum (fun a _ => ENNReal.mul_ne_top (hM i a) (hN a j))]
  simp_rw [ENNReal.toReal_mul, Matrix.map_apply]

/-- The extended powers remain finite and agree with the powers of the real matrix. -/
theorem ennreal_matrix_pow_toReal (M : Matrix ι ι ℝ≥0∞)
    (hM : ∀ i j, M i j ≠ ⊤) (k : ℕ) :
    (∀ i j, (M ^ k) i j ≠ ⊤) ∧
      (M ^ k).map ENNReal.toReal = (M.map ENNReal.toReal) ^ k := by
  induction k with
  | zero =>
    simp only [pow_zero]
    refine ⟨fun i j => ?_, ?_⟩
    · by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    · ext i j
      simp [Matrix.one_apply, apply_ite]
  | succ k ih =>
    rw [pow_succ, pow_succ, ennreal_matrix_mul_toReal ih.1 hM, ih.2]
    exact ⟨ennreal_matrix_mul_ne_top ih.1 hM, rfl⟩

end Thurston
