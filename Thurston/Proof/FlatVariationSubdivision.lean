module

public import Thurston.Proof.FlatLengthVariationBridge
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section

open Set Function Filter Topology MeasureTheory LiZhongQC
open scoped Manifold ContDiff ENNReal NNReal Interval

namespace Thurston

/-- The horizontal and vertical speeds of a smooth chart piece are
integrable up to its endpoints. -/
theorem intervalIntegrable_flat_variation
    (p root : ℝ → ℂ) {s t : ℝ} (hst : s < t)
    (hp : ContDiffOn ℝ 1 p (Icc s t)) (hr : ContinuousOn root (Icc s t))
    (L : ℂ → ℝ) (hL : Continuous L) :
    IntervalIntegrable (fun u => |L (root u * deriv p u)|) volume s t := by
  have hD := hp.continuousOn_derivWithin (uniqueDiffOn_Icc hst) le_rfl
  have hC : ContinuousOn (fun u => |L (root u * derivWithin p (Icc s t) u)|) (Icc s t) :=
    (hL.continuousOn.comp (hr.mul hD) (mapsTo_univ _ _)).abs
  have hInt : IntervalIntegrable (fun u => |L (root u * derivWithin p (Icc s t) u)|) volume s t :=
    hC.intervalIntegrable_of_Icc hst.le
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hst.le] at hInt ⊢
  refine hInt.congr_fun ?_ measurableSet_Ioo
  intro u hu
  change |L (root u * derivWithin p (Icc s t) u)| = |L (root u * deriv p u)|
  rw [derivWithin_of_mem_nhds (mem_of_superset (isOpen_Ioo.mem_nhds hu) Ioo_subset_Icc_self)]

/-- Intrinsic lengths are subadditive along a finite subdivision. -/
theorem phiLengthOn_le_sum_subdivision
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {a b : X} (q : X → ℂ → ℂ) (γ : Path a b)
    {n : ℕ} (τ : Fin (n + 1) → ℝ) (hτ : Monotone τ) :
    phiLengthOn q γ (τ 0) (τ (Fin.last n)) ≤
      ∑ i : Fin n, phiLengthOn q γ (τ i.castSucc) (τ i.succ) := by
  induction n with
  | zero =>
    refine le_of_eq ?_
    simp only [Fin.last_zero, Fin.sum_univ_zero]
    refine le_antisymm ?_ bot_le
    unfold phiLengthOn
    refine iInf_le_of_le 0 (iInf_le_of_le (fun _ => τ 0)
      (iInf_le_of_le Fin.elim0 (iInf_le_of_le
        ⟨rfl, rfl, monotone_const, fun i => Fin.elim0 i⟩ ?_)))
    simp
  | succ n ih =>
    let ρ (i : Fin (n + 1)) := τ i.castSucc
    have hρ : Monotone ρ := fun i j hij => hτ hij
    have hSplit := LiZhongQC.s25i_split_le (q := q) γ
      (hτ (Fin.zero_le (Fin.last n).castSucc)) (hτ (Fin.le_last (Fin.last n).castSucc))
    refine hSplit.trans ?_
    rw [Fin.sum_univ_castSucc]
    exact add_le_add_left (ih ρ hρ) _

end Thurston

