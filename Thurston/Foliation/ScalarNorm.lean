module

public import Thurston.Foliation.TeichNorm

@[expose] public section

/-! # Scaling the measured-foliation norm -/

open Set Topology LiZhongQC
open scoped NNReal ENNReal Manifold ContDiff

noncomputable section
namespace Thurston

universe u
variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S}

/-- Pointwise scaling preserves the closure of weighted simple classes. -/
theorem scaled_coordinates_mem_MF (c : ℝ≥0) {F : SimpleClass A → ℝ≥0∞} (hF : F ∈ MF A) :
    (fun β => (c : ℝ≥0∞) * F β) ∈ MF A := by
  let k (G : SimpleClass A → ℝ≥0∞) (β : SimpleClass A) := (c : ℝ≥0∞) * G β
  let W := range fun p : ℝ≥0 × SimpleClass A => weightedCurve A p.1 p.2
  rcases hF with hF | hF
  · left
    have hcont : Continuous k := continuous_pi fun β =>
      (ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp (continuous_apply β)
    have hW : k '' W ⊆ W := by
      rintro _ ⟨_, ⟨⟨t, α⟩, rfl⟩, rfl⟩
      exact ⟨(c * t, α), by ext β; simp [k, weightedCurve, mul_assoc]⟩
    exact closure_mono hW (image_closure_subset_closure_image hcont ⟨F, hF, rfl⟩)
  · have hz : F = 0 := hF
    subst F
    rw [show (fun β : SimpleClass A => (c : ℝ≥0∞) * (0 : SimpleClass A → ℝ≥0∞) β) = 0 by
      ext β
      simp]
    exact zero_mem_MF A

theorem teichNormSq_scale (x : Teich S (A : Set S)) (c : ℝ≥0) (F : SimpleClass A → ℝ≥0∞) :
    teichNormSq x (fun β => (c : ℝ≥0∞) * F β) = (c : ℝ≥0∞) ^ 2 * teichNormSq x F := by
  induction x using Quotient.inductionOn with
  | h m =>
    change normSq m (fun β => (c : ℝ≥0∞) * F β) = (c : ℝ≥0∞) ^ 2 * normSq m F
    simp only [normSq, ENNReal.mul_iSup, mul_pow, mul_assoc]

/-- The finite norm locus is closed under scaling in the same marking. -/
def FiniteMF.scale {o : Teich S (A : Set S)} (c : ℝ≥0) (F : FiniteMF o) : FiniteMF o :=
  ⟨fun β => (c : ℝ≥0∞) * F.1 β, scaled_coordinates_mem_MF c F.2.1, by
    rw [teichNormSq_scale]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) F.2.2⟩

namespace TeichM

variable {g : ℕ} (hg : HasGenus S g) (hex : ¬ IsExceptionalType g A.card 0)
  {o : TeichM S A hg hex}

theorem foliationNorm_scale (x : TeichM S A hg hex) (c : ℝ≥0) (F : FiniteMF o) :
    foliationNorm hg hex x (F.scale c) = (c : ℝ) * foliationNorm hg hex x F := by
  change Real.sqrt (teichNormSq x (fun β => (c : ℝ≥0∞) * F.1 β)).toReal =
    (c : ℝ) * Real.sqrt (teichNormSq x F.1).toReal
  rw [teichNormSq_scale (x : Teich S (A : Set S)) c F.1, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal,
    Real.sqrt_mul (sq_nonneg _)]
  exact congrArg (fun s : ℝ => s * Real.sqrt (teichNormSq x F.1).toReal) (Real.sqrt_sq c.2)

/-- A unit vertical foliation for the ray from the second structure
through the first attains the distortion bound at any positive norm. -/
theorem exists_foliationNorm_attaining_distortion
    (hvertical : ∀ x y : TeichM S A hg hex, ∃ F : FiniteMF o,
      foliationNorm hg hex y F = 1 ∧ foliationNorm hg hex x F = Real.exp (-dist x y))
    (x y : TeichM S A hg hex) (c : ℝ) (hc : 0 < c) :
    ∃ F : FiniteMF o, foliationNorm hg hex x F = c ∧
      foliationNorm hg hex y F = c * Real.exp (dist x y) := by
  obtain ⟨F, hy, hx⟩ := hvertical x y
  let a : ℝ≥0 := ⟨c * Real.exp (dist x y), mul_nonneg hc.le (Real.exp_pos _).le⟩
  refine ⟨F.scale a, ?_, ?_⟩
  · rw [foliationNorm_scale, hx]
    change (c * Real.exp (dist x y)) * Real.exp (-dist x y) = c
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  · rw [foliationNorm_scale, hy, mul_one]
    rfl

end TeichM
end Thurston
