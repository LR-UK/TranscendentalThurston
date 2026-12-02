module

public import Thurston.Modulus.AnnulusIntersectionBound
public import Thurston.Modulus.MarkedModulusPositivity
public import Thurston.Topology.MarkedCurveTransport
public import Thurston.Foliation.TeichNorm

@[expose] public section

/-! # Finiteness of the modulus norm of a weighted simple curve -/

open Set LiZhongQC
open scoped Manifold ContDiff ENNReal

namespace Thurston

/-- The annular intersection bound passes to the suprema over annuli
in the two free homotopy classes. -/
theorem loopInt_sq_mul_curveMod_mul_curveMod_le_one
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
    (α β : C(Circle, X)) :
    (loopInt α β : ℝ≥0∞) ^ 2 * (curveMod α * curveMod β) ≤ 1 := by
  simp only [curveMod]
  simp_rw [ENNReal.iSup_mul, ENNReal.mul_iSup]
  refine iSup_le fun A => iSup_le fun hA => iSup_le fun B => iSup_le fun hB => ?_
  rw [← loopInt_congr (show UnorientedHomotopic A.core α from hA)
    (show UnorientedHomotopic B.core β from hB)]
  exact A.loopInt_sq_mul_mod_mul_mod_le_one B

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S}

/-- The intersection inequality is invariant under the marking. -/
theorem SimpleClass.int_sq_mul_mod_product_le_one
    (m : MarkedStructure S) (α β : SimpleClass A) :
    (α.int β : ℝ≥0∞) ^ 2 * (α.mod m * β.mod m) ≤ 1 := by
  induction α using Quotient.inductionOn with
  | h α =>
    induction β using Quotient.inductionOn with
    | h β =>
      let e := m.puncturedMarking A
      change (loopInt α.loop β.loop : ℝ≥0∞) ^ 2 * (markedMod A m α.loop * markedMod A m β.loop) ≤ 1
      unfold markedMod
      rw [← loopInt_comp_homeomorph e α.loop β.loop]
      exact loopInt_sq_mul_curveMod_mul_curveMod_le_one _ _

/-- The norm of a unit-weight simple curve times its modulus is at most
one, independently of the attainment part of modulus duality. -/
theorem normSq_weightedCurve_mul_mod_le_one
    (m : MarkedStructure S) (α : SimpleClass A) :
    normSq m (weightedCurve A 1 α) * α.mod m ≤ 1 := by
  rw [normSq, ENNReal.iSup_mul]
  refine iSup_le fun β => ?_
  simpa only [weightedCurve, ENNReal.coe_one, one_mul, mul_assoc, mul_comm (β.mod m) (α.mod m)]
    using α.int_sq_mul_mod_product_le_one m β

/-- Unit-weight simple curves have finite norm on every nonexceptional
marked conformal structure. -/
theorem normSq_weightedCurve_ne_top
    {g : ℕ} (hg : HasGenus S g) (hex : ¬ IsExceptionalType g A.card 0)
    (m : MarkedStructure S) (α : SimpleClass A) :
    normSq m (weightedCurve A 1 α) ≠ ⊤ := by
  have hm := α.mod_mem_Ioo hg hex m
  have h := (ENNReal.le_div_iff_mul_le (Or.inl hm.1.ne') (Or.inl hm.2.ne)).2
    (normSq_weightedCurve_mul_mod_le_one m α)
  exact (h.trans_lt (ENNReal.div_lt_top ENNReal.one_ne_top hm.1.ne')).ne

/-- Finiteness of unit-weight simple curves descends to Teichmüller space. -/
theorem teichNormSq_weightedCurve_ne_top
    {g : ℕ} (hg : HasGenus S g) (hex : ¬ IsExceptionalType g A.card 0)
    (m : Teich S (A : Set S)) (α : SimpleClass A) :
    teichNormSq m (weightedCurve A 1 α) ≠ ⊤ := by
  induction m using Quotient.inductionOn with
  | h m => exact normSq_weightedCurve_ne_top hg hex m α

end Thurston
