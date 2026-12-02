module

public import Thurston.Obstruction.StableIteration
public import Thurston.Obstruction.MarkedParallelLiftAnnuli
public import Thurston.Obstruction.GeometricMatrixFinite
public import Thurston.Obstruction.Perron
public import Thurston.Obstruction.MulticurveNorm

@[expose] public section

/-! # The weighted annuli of a Perron vector on all marked pullbacks -/

open Set Function SurfaceDynamics LiZhongQC Matrix
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace Thurston

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  {f : LocalMap S} {A : Finset S} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The modulus lower estimate from the positive support of a Perron vector.
The input annuli are the disjoint cylinders in the initial representation. -/
theorem perron_weight_le_markedMod_mul_of_annuli
    (hf : Continuous f.map) (hsing : f.singularValues ⊆ (A : Set S))
    (hA : ∀ x : f.source, (x : S) ∈ (A : Set S) → f.map x ∈ (A : Set S))
    (c : ι → CurveRep A) (hstable : IsStableCurveFamily hA c)
    (hrel : PreservesInessentialOrPeripheralLifts hA)
    (hentry : ∀ i j, thurstonMatrixExtended hA c i j ≠ ⊤)
    {l : ℝ} (hl : 1 ≤ l) {v : ι → ℝ} (hv : 0 ≤ v)
    (heigen : thurstonMatrix hA c *ᵥ v = l • v)
    {M : ℕ → MarkedStructure S} {k : ℕ} (hk : 0 < k) (hc : IsPullbackChain f M k)
    (p₀ : puncturedOpens ((M 0).markImage A))
    {π : ℂ → (M k).carrier} (hπ : MS.IsHoloDiscCover ((M k).markImage A : Set _) π)
    (D : {j // 0 < v j} → ConfAnnulus (puncturedOpens ((M 0).markImage A)))
    (hD : ∀ j, (D j).HasCore (((M 0).puncturedMarking A : C(_, _)).comp (c j.1).loop))
    (hdisj : Pairwise fun i j => Disjoint (D i).image (D j).image)
    {N : ℝ≥0∞} (hN : ∀ j, ENNReal.ofReal (v j.1) ≤ (D j).mod * N)
    (i : ι) :
    ENNReal.ofReal (l ^ k * v i) ≤ SimpleClass.mod (M k) (Quotient.mk _ (c i)) * N := by
  let T := thurstonMatrixExtended hA c
  let w (j : ι) := ENNReal.ofReal (v j)
  have hmid := hstable.representsIntermediateLifts hA hf hsing hrel
  have hpows (n : ℕ) : (thurstonMatrix hA c ^ n) *ᵥ v = (l ^ n) • v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, heigen, smul_smul, pow_succ]
  have hsum : (∑' L : Σ j : {j // 0 < v j}, GeometricLiftsInClass hA k (c i) (c j.1),
      w L.1.1 * ((L.2.1.choose.degree : ℕ) : ℝ≥0∞)⁻¹) = ((T ^ k).mulVec w) i := by
    have he (j : {j // 0 < v j}) :
        (∑' L : GeometricLiftsInClass hA k (c i) (c j.1),
          w j.1 * ((L.1.choose.degree : ℕ) : ℝ≥0∞)⁻¹) = (T ^ k) i j.1 * w j.1 := by
      rw [ENNReal.tsum_mul_left, mul_comm]
      change thurstonIterateMatrixExtended hA c k i j.1 * w j.1 = _
      rw [thurstonIterateMatrixExtended_eq_pow hA c hf hsing hstable.1 hmid k hk]
    rw [tsum_sigma', tsum_fintype]
    simp_rw [he]
    rw [← Finset.sum_subtype (p := fun j => 0 < v j)
      (Finset.univ.filter (fun j => 0 < v j)) (by simp) (fun j => (T ^ k) i j * w j)]
    change (∑ j ∈ Finset.univ.filter (fun j => 0 < v j), (T ^ k) i j * w j) =
      ∑ j, (T ^ k) i j * w j
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split
    · rfl
    · rename_i hj
      simp [w, le_antisymm (le_of_not_gt hj) (hv j)]
  have hfin : ((T ^ k).mulVec w) i ≠ ⊤ := by
    apply ENNReal.sum_ne_top.2
    exact fun j _ => ENNReal.mul_ne_top ((ennreal_matrix_pow_toReal T hentry k).1 i j) ENNReal.ofReal_lt_top.ne
  have hre : (((T ^ k).mulVec w) i).toReal = l ^ k * v i := by
    have h := (ennreal_matrix_pow_toReal T hentry k)
    change (∑ j, (T ^ k) i j * w j).toReal = _
    rw [ENNReal.toReal_sum (fun j _ => ENNReal.mul_ne_top (h.1 i j) ENNReal.ofReal_lt_top.ne)]
    have hsum' : (∑ j, ((T ^ k) i j * w j).toReal) = ((T ^ k).map ENNReal.toReal).mulVec v i := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [ENNReal.toReal_mul, show (w j).toReal = v j from ENNReal.toReal_ofReal (hv j)]
      rfl
    rw [hsum', h.2]
    exact congrFun (hpows k) i
  have hmod := tsum_geometric_mod_div_degree_le_markedMod hf hsing hA hc p₀ hπ
    (c i) (fun j : {j // 0 < v j} => c j.1) D hD hdisj
  rw [← hre, ENNReal.ofReal_toReal hfin, ← hsum]
  calc
    _ ≤ ∑' L : Σ j : {j // 0 < v j}, GeometricLiftsInClass hA k (c i) (c j.1),
        ((D L.1).mod * ((L.2.1.choose.degree : ℕ) : ℝ≥0∞)⁻¹) * N := by
      refine tsum_le_tsum fun L => ?_
      rw [mul_right_comm]
      gcongr
      exact hN L.1
    _ ≤ _ := by rw [ENNReal.tsum_mul_right]; gcongr

end Thurston
