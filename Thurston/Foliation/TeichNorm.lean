module

public import Thurston.Foliation.NormCompactness
public import Thurston.Teichmuller.LZProper

@[expose] public section

/-! # The foliation norm in marked Teichmüller coordinates -/

open Set Filter Topology LiZhongQC
open scoped ENNReal Manifold ContDiff

noncomputable section

namespace Thurston

universe u

variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S} {g : ℕ}

/-- Equivalent marked structures have the same squared foliation norm. -/
theorem normSq_eq_of_markedEquiv {m m' : MarkedStructure S}
    (h : MarkedStructure.Equiv (A : Set S) m m') (F : SimpleClass A → ℝ≥0∞) :
    normSq m F = normSq m' F := by
  have h₁ := normSq_le_exp_teichDist m m' F
  have h₂ := normSq_le_exp_teichDist m' m F
  rw [MarkedStructure.teichDist_eq_zero_of_equiv h] at h₁
  rw [MarkedStructure.teichDist_eq_zero_of_equiv h.symm] at h₂
  exact le_antisymm (by simpa using h₁) (by simpa using h₂)

/-- The squared modulus norm descends to marked conformal structures. -/
def teichNormSq (x : Teich S (A : Set S)) (F : SimpleClass A → ℝ≥0∞) : ℝ≥0∞ :=
  Quotient.lift (fun m : MarkedStructure S => normSq m F)
    (fun _ _ h => normSq_eq_of_markedEquiv h F) x

/-- Finite measured foliations in the intersection-function model.
The finite norm condition is independent of the base marking. -/
abbrev FiniteMF (o : Teich S (A : Set S)) :=
  {F : SimpleClass A → ℝ≥0∞ // F ∈ MF A ∧ teichNormSq o F ≠ ⊤}

namespace TeichM

variable (hg : HasGenus S g) (hex : ¬ IsExceptionalType g A.card 0)
  {o : TeichM S A hg hex}

theorem teichNormSq_le_exp_dist (x y : TeichM S A hg hex) (F : SimpleClass A → ℝ≥0∞) :
    teichNormSq y F ≤ ENNReal.ofReal (Real.exp (2 * dist x y)) * teichNormSq x F := by
  rw [dist_comm x y]
  induction x using Quotient.inductionOn with
  | h m =>
  induction y using Quotient.inductionOn with
  | h m' =>
  exact normSq_le_exp_teichDist m' m F

theorem teichNormSq_ne_top (F : FiniteMF o) (x : TeichM S A hg hex) :
    teichNormSq x F.1 ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top F.2.2)
    (teichNormSq_le_exp_dist hg hex o x F.1)

/-- The real norm on the finite part of the measured-foliation space. -/
def foliationNorm (x : TeichM S A hg hex) (F : FiniteMF o) : ℝ :=
  Real.sqrt (teichNormSq x F.1).toReal

theorem foliationNorm_nonneg (x : TeichM S A hg hex) (F : FiniteMF o) :
    0 ≤ foliationNorm hg hex x F := Real.sqrt_nonneg _

theorem foliationNorm_le_exp_dist (x y : TeichM S A hg hex) (F : FiniteMF o) :
    foliationNorm hg hex y F ≤ Real.exp (dist x y) * foliationNorm hg hex x F := by
  have hf := teichNormSq_ne_top hg hex F x
  have hfin : ENNReal.ofReal (Real.exp (2 * dist x y)) * teichNormSq x F.1 ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf
  have h := ENNReal.toReal_mono hfin (teichNormSq_le_exp_dist hg hex x y F.1)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h
  have hs := Real.sqrt_le_sqrt h
  rw [Real.sqrt_mul (Real.exp_pos _).le] at hs
  have he : Real.exp (2 * dist x y) = Real.exp (dist x y) ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [he, Real.sqrt_sq (Real.exp_pos _).le] at hs
  exact hs

/-- Modulus distortion gives continuity in the Teichmüller variable
for each finite measured foliation. -/
theorem continuous_foliationNorm_left (F : FiniteMF o) :
    Continuous (fun x => foliationNorm hg hex x F) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hd : Tendsto (fun y : TeichM S A hg hex => dist x y) (𝓝 x) (𝓝 0) := by
    have h : Continuous (fun y : TeichM S A hg hex => dist x y) := continuous_const.dist continuous_id
    simpa only [dist_self] using h.tendsto x
  have hup (y : TeichM S A hg hex) := foliationNorm_le_exp_dist hg hex x y F
  have hlow (y : TeichM S A hg hex) :
      Real.exp (-dist x y) * foliationNorm hg hex x F ≤ foliationNorm hg hex y F := by
    have h := foliationNorm_le_exp_dist hg hex y x F
    rw [dist_comm y x] at h
    have he := mul_le_mul_of_nonneg_left h (Real.exp_pos (-dist x y)).le
    rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at he
  have hlo := ((Real.continuous_exp.tendsto 0).comp (by simpa using hd.neg)).mul_const
    (foliationNorm hg hex x F)
  have hhi := ((Real.continuous_exp.tendsto 0).comp hd).mul_const (foliationNorm hg hex x F)
  simp only [Real.exp_zero, one_mul] at hlo hhi
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi hlow hup

/-- The unit ball of the finite measured-foliation model is compact.
This is the compactness input used to extract a subsequence of
maximising foliations in the ray proof. -/
theorem isCompact_foliationNorm_unitBall (x : TeichM S A hg hex) :
    IsCompact {F : FiniteMF o | foliationNorm hg hex x F ≤ 1} := by
  let K := MF A ∩ {F : SimpleClass A → ℝ≥0∞ | teichNormSq x F ≤ 1}
  have hc : IsCompact K := by
    change IsCompact (MF A ∩ {F : SimpleClass A → ℝ≥0∞ | teichNormSq x F ≤ 1})
    induction x using Quotient.inductionOn with
    | h m => exact isCompact_MF_normSq_sublevel m (1 : ℝ≥0∞)
  have he : {F : FiniteMF o | foliationNorm hg hex x F ≤ 1} = Subtype.val ⁻¹' K := by
    ext F
    simp only [mem_setOf_eq, K, mem_preimage, mem_inter_iff, F.2.1, true_and, foliationNorm]
    rw [Real.sqrt_le_iff, and_iff_right zero_le_one, one_pow]
    exact ENNReal.toReal_le_toReal (teichNormSq_ne_top hg hex F x) ENNReal.one_ne_top
  rw [he]
  refine Topology.IsEmbedding.subtypeVal.isCompact_preimage' hc ?_
  intro F hF
  refine ⟨⟨F, hF.1, ?_⟩, rfl⟩
  have hf : teichNormSq x F ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hF.2
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf)
    (teichNormSq_le_exp_dist hg hex x o F)

end TeichM
end Thurston
