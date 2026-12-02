module

public import Thurston.Foliation.Basic
public import Mathlib.Topology.Order.MonotoneConvergence

@[expose] public section

/-! # Rescaled foliation area along one marked pullback ray -/

open Filter Topology LiZhongQC
open scoped ENNReal NNReal Manifold ContDiff

noncomputable section

namespace Thurston

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S}

/-- The energy of the rescaled area measure on the marked pullback at one time. -/
def rayEnergy (M : ℝ≥0 → MarkedStructure S) (G : SimpleClass A → ℝ≥0∞) (t : ℝ≥0) :=
  ENNReal.ofReal (Real.exp (2 * (t : ℝ))) * normSq (M t) G

/-- The rescaled energies increase when the relative marked distance is bounded by
the elapsed ray time. This is the modulus-distortion step of the two-time estimate. -/
theorem monotone_rayEnergy (M : ℝ≥0 → MarkedStructure S) (G : SimpleClass A → ℝ≥0∞)
    (hM : ∀ s t : ℝ≥0, s ≤ t → MarkedStructure.teichDist (A : Set S) (M s) (M t) ≤
      (t : ℝ) - (s : ℝ)) :
    Monotone (rayEnergy M G) := by
  intro s t hst
  have hnorm := normSq_le_exp_teichDist (M s) (M t) G
  have hdist : ENNReal.ofReal (Real.exp (2 * MarkedStructure.teichDist (A : Set S) (M s) (M t))) ≤
      ENNReal.ofReal (Real.exp (2 * ((t : ℝ) - s))) :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith [hM s t hst]))
  have hle := hnorm.trans (mul_le_mul' hdist (le_refl _))
  calc
    rayEnergy M G s ≤ ENNReal.ofReal (Real.exp (2 * (s : ℝ))) *
        (ENNReal.ofReal (Real.exp (2 * ((t : ℝ) - s))) * normSq (M t) G) :=
      mul_le_mul' le_rfl hle
    _ = rayEnergy M G t := by
      rw [rayEnergy, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      congr 3
      ring

/-- The uniform ray bound gives a common upper bound for the energies at the fixed depth. -/
theorem rayEnergy_le_of_ray_bound (M : ℝ≥0 → MarkedStructure S) (G : SimpleClass A → ℝ≥0∞)
    {C : ℝ≥0∞} (hG : ∀ t : ℝ≥0, normSq (M t) G ≤ C *
      ENNReal.ofReal (Real.exp (-(2 * (t : ℝ))))) (t : ℝ≥0) :
    rayEnergy M G t ≤ C := by
  calc
    rayEnergy M G t ≤ ENNReal.ofReal (Real.exp (2 * (t : ℝ))) *
        (C * ENNReal.ofReal (Real.exp (-(2 * (t : ℝ))))) := mul_le_mul' le_rfl (hG t)
    _ = C * (ENNReal.ofReal (Real.exp (2 * (t : ℝ))) *
        ENNReal.ofReal (Real.exp (-(2 * (t : ℝ))))) := by ac_rfl
    _ = C := by
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, add_neg_cancel,
        Real.exp_zero, ENNReal.ofReal_one, mul_one]

/-- The energies converge to a finite positive limit when the initial norm is positive
and the ray bound has a finite constant. -/
theorem exists_pos_finite_rayEnergy_limit (M : ℝ≥0 → MarkedStructure S)
    (G : SimpleClass A → ℝ≥0∞) (hmono : Monotone (rayEnergy M G)) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hE : ∀ t, rayEnergy M G t ≤ C) (h0 : 0 < normSq (M 0) G) :
    ∃ E : ℝ≥0∞, 0 < E ∧ E ≤ C ∧ E ≠ ⊤ ∧ Tendsto (rayEnergy M G) atTop (𝓝 E) := by
  let E := ⨆ t, rayEnergy M G t
  have hEC : E ≤ C := iSup_le hE
  have he0 : rayEnergy M G 0 = normSq (M 0) G := by simp [rayEnergy]
  exact ⟨E, (he0.symm ▸ h0).trans_le (le_iSup (rayEnergy M G) 0), hEC,
    ne_top_of_le_ne_top hC hEC, tendsto_atTop_iSup hmono⟩

end Thurston

