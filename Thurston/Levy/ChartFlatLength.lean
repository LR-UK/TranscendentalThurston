module

public import Thurston.Levy.CapCrossingLength

@[expose] public section

/-! # Intrinsic flat length in a single conformal chart -/

open Set Filter Topology MeasureTheory Function LiZhongQC
open scoped ENNReal NNReal Manifold ContDiff

namespace Thurston

private theorem sum_lintegral_subintervals_le
    (G : ℝ → ℝ≥0∞) (n : ℕ) (τ : Fin (n + 1) → ℝ) (hτ : Monotone τ) :
    (∑ i : Fin n, ∫⁻ u in Ioo (τ i.castSucc) (τ i.succ), G u) ≤
      ∫⁻ u in Ioo (τ 0) (τ (Fin.last n)), G u := by
  let U (i : Fin n) := Ioo (τ i.castSucc) (τ i.succ)
  have hdisj (i j : Fin n) (hij : i < j) : Disjoint (U i) (U j) := by
    have he : i.succ ≤ j.castSucc := by
      change i.val + 1 ≤ j.val
      exact hij
    exact Set.disjoint_left.2 fun z hi hj =>
      (not_lt_of_ge (hτ he)) (hj.1.trans hi.2)
  have hpair : Pairwise (Disjoint on U) := fun i j h =>
    (lt_or_gt_of_ne h).elim (hdisj i j) (fun hij => (hdisj j i hij).symm)
  have hsub : (⋃ i, U i) ⊆ Ioo (τ 0) (τ (Fin.last n)) := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact ⟨(hτ (Fin.zero_le _)).trans_lt hi.1, hi.2.trans_le (hτ (Fin.le_last _))⟩
  calc
    _ = ∫⁻ u in ⋃ i, U i, G u := by
      rw [lintegral_iUnion (fun _ => measurableSet_Ioo) hpair, tsum_fintype]
    _ ≤ _ := lintegral_mono_set hsub

/-- Given an admissible chart subdivision, the intrinsic flat length of
a path in a conformal chart is its single-coordinate length integral. -/
theorem phiLengthOn_eq_chart_lintegral_of_partition
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    {q : X → ℂ → ℂ} {a b : X} (γ : Path a b) (e : OpenPartialHomeomorph X ℂ)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X) (p : ℂ → ℂ)
    (hcov : ∀ y z, z ∈ e.target → e.symm z ∈ (chartAt ℂ y).source →
      p z = q y (chartAt ℂ y (e.symm z)) * deriv (chartAt ℂ y ∘ e.symm) z ^ 2)
    {s t : ℝ} (hsrc : ∀ u ∈ Icc s t, γ.extend u ∈ e.source)
    (n : ℕ) (τ : Fin (n + 1) → ℝ) (y : Fin n → X)
    (hs : τ 0 = s) (ht : τ (Fin.last n) = t) (hmono : Monotone τ)
    (hpart : ∀ i : Fin n, γ.extend '' Icc (τ i.castSucc) (τ i.succ) ⊆ (chartAt ℂ (y i)).source ∧
      ∃ K : ℝ≥0, LipschitzOnWith K (fun v : ℝ => chartAt ℂ (y i) (γ.extend v))
        (Icc (τ i.castSucc) (τ i.succ))) :
    phiLengthOn q γ s t = ∫⁻ u in Ioo s t,
      phiDensity p (e (γ.extend u)) * ‖deriv (fun v : ℝ => e (γ.extend v)) u‖ₑ := by
  refine le_antisymm ?_ (chart_lintegral_le_phiLengthOn_in_chart γ e he p hcov hsrc)
  let G (u : ℝ) := phiDensity p (e (γ.extend u)) * ‖deriv (fun v : ℝ => e (γ.extend v)) u‖ₑ
  unfold phiLengthOn
  refine iInf_le_of_le n (iInf_le_of_le τ (iInf_le_of_le y (iInf_le_of_le ⟨hs, ht, hmono, hpart⟩ ?_)))
  calc
    _ = ∑ i : Fin n, ∫⁻ u in Ioo (τ i.castSucc) (τ i.succ), G u := by
      refine Finset.sum_congr rfl fun i _ => setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
      have hu' : u ∈ Icc s t :=
        ⟨hs ▸ (hmono (Fin.zero_le i.castSucc)).trans hu.1.le,
          ht ▸ hu.2.le.trans (hmono (Fin.le_last i.succ))⟩
      have h₁ := hsrc u hu'
      have h₂ := (hpart i).1 ⟨u, ⟨hu.1.le, hu.2.le⟩, rfl⟩
      refine (density_speed_in_chart e he p (y i) γ.continuous_extend.continuousAt h₁ h₂ ?_).symm
      have hc := hcov (y i) (e (γ.extend u)) (e.map_source h₁) (by rwa [e.left_inv h₁])
      rwa [e.left_inv h₁] at hc
    _ ≤ _ := by simpa only [hs, ht] using sum_lintegral_subintervals_le G n τ hmono

end Thurston
