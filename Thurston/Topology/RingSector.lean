module

public import Thurston.Topology.AnnulusWinding

@[expose] public section

/-! # The ring region lies in a closed sub-annulus, and its lift in a closed sector

Assembly step 1 of the injectivity argument in band route A (`docs/BAND-PLAN.md`).

* `ball_subset_inside`: if a Jordan curve `C` encloses `0` and `|w| ≥ m > 0` on `C`, then the
  ball `|w| < m` lies inside `C`.
* `ringRegion_subset_closedAnnulus`: the closure-side set `filledHull C₁ \ (filledHull C₂ \ C₂)`
  (the ring region together with both curves) lies in `m ≤ |w| ≤ M`, where `M` is the maximal
  modulus on the outer curve and `m` the minimal modulus on the inner curve.
* `arg_mem_Icc_of_norm_hqMap`: `m ≤ |hqMap ℓ z| ≤ M` with `e^{-2π²/ℓ} < m` and `M < 1` puts
  `arg z` in a closed interval `[θ₁, θ₂] ⊂ (0, π)`, since `|hqMap ℓ z| = exp(-2π arg z / ℓ)`.
-/

open Set Metric Complex Topology TauCeti

noncomputable section

namespace Thurston

/-- The ball of the minimal modulus lies inside a Jordan curve around `0`. -/
theorem ball_subset_inside {C : Set ℂ} (hC : IsJordanCurve C) (h0 : (0 : ℂ) ∈ filledHull C)
    {m : ℝ} (hm : 0 < m) (hCm : ∀ w ∈ C, m ≤ ‖w‖) : ball (0 : ℂ) m ⊆ filledHull C \ C := by
  have h0C : (0 : ℂ) ∉ C := fun h => by have := hCm 0 h; simp at this; linarith
  rw [hC.filledHull_sdiff_eq_connectedComponentIn ⟨h0, h0C⟩]
  refine (convex_ball (0 : ℂ) m).isPreconnected.subset_connectedComponentIn
    (mem_ball_self hm) fun w hw hwC => ?_
  have := hCm w hwC
  rw [mem_ball, dist_zero_right] at hw
  linarith

/-- **The ring region with its boundary lies in a closed sub-annulus.** -/
theorem ringRegion_subset_closedAnnulus {C₁ C₂ : Set ℂ} (h₁ : IsJordanCurve C₁)
    (h₂ : IsJordanCurve C₂) (h0 : (0 : ℂ) ∈ filledHull C₂) {m M : ℝ} (hm : 0 < m)
    (hC₂m : ∀ w ∈ C₂, m ≤ ‖w‖) (hC₁M : ∀ w ∈ C₁, ‖w‖ ≤ M) {w : ℂ}
    (hw : w ∈ filledHull C₁) (hw2 : w ∉ filledHull C₂ \ C₂) : m ≤ ‖w‖ ∧ ‖w‖ ≤ M := by
  constructor
  · by_contra h
    push_neg at h
    exact hw2 (ball_subset_inside h₂ h0 hm hC₂m (by simpa using h))
  · have hfh : filledHull C₁ ⊆ closedBall 0 M :=
      (filledHull_subset_closedConvexHull h₁.nonempty).trans
        (closedConvexHull_min (fun z hz => by
          rw [mem_closedBall, dist_zero_right]; exact hC₁M z hz) (convex_closedBall 0 M)
          isClosed_closedBall)
    simpa using hfh hw

/-- **Closed sub-annuli lift to closed sectors.** -/
theorem arg_mem_Icc_of_norm_hqMap {ℓ : ℝ} (hℓ : 0 < ℓ) {z : ℂ} {m M : ℝ}
    (hm : Real.exp (-(2 * Real.pi ^ 2 / ℓ)) < m) (hM : M < 1)
    (h : m ≤ ‖hqMap ℓ z‖ ∧ ‖hqMap ℓ z‖ ≤ M) :
    0 < -(ℓ * Real.log M / (2 * Real.pi)) ∧ -(ℓ * Real.log m / (2 * Real.pi)) < Real.pi ∧
      arg z ∈ Icc (-(ℓ * Real.log M / (2 * Real.pi))) (-(ℓ * Real.log m / (2 * Real.pi))) := by
  have hmpos : 0 < m := (Real.exp_pos _).trans hm
  have hMpos : 0 < M := hmpos.trans_le (h.1.trans h.2)
  have hpi : 0 < 2 * Real.pi := by positivity
  rw [norm_hqMap hℓ] at h
  obtain ⟨h1, h2⟩ := h
  -- take logarithms
  have l1 : Real.log m ≤ -(2 * Real.pi * arg z / ℓ) := by
    rw [← Real.log_exp (-(2 * Real.pi * arg z / ℓ))]; exact Real.log_le_log hmpos h1
  have l2 : -(2 * Real.pi * arg z / ℓ) ≤ Real.log M := by
    rw [← Real.log_exp (-(2 * Real.pi * arg z / ℓ))]
    exact Real.log_le_log (Real.exp_pos _) h2
  have lM : Real.log M < 0 := Real.log_neg hMpos hM
  have lm : -(2 * Real.pi ^ 2 / ℓ) < Real.log m := by
    rw [Real.lt_log_iff_exp_lt hmpos]; exact hm
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : ℓ * Real.log M < 0 := mul_neg_of_pos_of_neg hℓ lM
    have := div_neg_of_neg_of_pos this hpi
    linarith
  · rw [neg_lt, lt_div_iff₀ hpi]
    have : ℓ * (-(2 * Real.pi ^ 2 / ℓ)) < ℓ * Real.log m := mul_lt_mul_of_pos_left lm hℓ
    have e : ℓ * (-(2 * Real.pi ^ 2 / ℓ)) = -Real.pi * (2 * Real.pi) := by field_simp; try ring
    linarith
  · rw [neg_le, le_div_iff₀ hpi]
    have := mul_le_mul_of_nonneg_left l2 hℓ.le
    have e : ℓ * -(2 * Real.pi * arg z / ℓ) = -(arg z * (2 * Real.pi)) := by field_simp; try ring
    linarith
  · rw [le_neg, div_le_iff₀ hpi]
    have := mul_le_mul_of_nonneg_left l1 hℓ.le
    have e : ℓ * -(2 * Real.pi * arg z / ℓ) = -(arg z * (2 * Real.pi)) := by field_simp; try ring
    linarith

end Thurston
