module

public import Thurston.Topology.AnnulusPair
public import Thurston.Topology.RingRegion
public import TauCeti.Analysis.Complex.PlaneSeparation.Basic
public import TauCeti.Analysis.Complex.ContinuousLog.Basic

@[expose] public section

/-! # Annulus loops wind around the hole

Let `α̂` be the annulus loop of a lift `Γ` with dilation deck element `M ∘ G = kM`
(`exists_annulus_loop_of_dilation`), so `α̂(e^{2πis}) = hqMap ℓ (M(Γ s))` with `ℓ = |log k|`.

**Theorem** (`zero_mem_filledHull_annulus_loop`). `0` lies in the filled hull of the image of `α̂`:
the loop surrounds the hole of the annulus.

**Proof.** Otherwise `z ↦ z` has a continuous logarithm `L` on the image (Tau Ceti
`hasContinuousLogOn_sub_iff_notMem_filledHull`), and `u(s) = L(α̂(e^{2πis}))` is `1`-periodic.
`v(s) = 2πi log(M(Γ s)) / ℓ` is another continuous logarithm of the same function. So `v - u` is a
constant multiple of `2πi` (Tau Ceti `exists_int_forall_eq_add_of_exp_eq`). But
`v(s + 1) - v(s) = 2πi log k / ℓ = ±2πi ≠ 0` while `u(s + 1) = u(s)`.

With `annulus_loops_disjoint`, two disjoint homotopic curves become disjoint Jordan curves around
`0`, so one lies inside the other. This feeds the ring region (`isDoublyConnected_ringRegion`).
-/

open Set Metric Complex Topology TauCeti

noncomputable section

namespace Thurston.MS.IsHoloDiscCover

variable {X : Type*} [TopologicalSpace X] {π : ℂ → X}

/-- **An annulus loop surrounds the hole.** -/
theorem zero_mem_filledHull_annulus_loop (Γ : C(ℝ, ball (0 : ℂ) 1)) {G : ℂ → ℂ}
    (hGΓ : ∀ s, (Γ (s + 1) : ℂ) = G (Γ s)) {ζ : ℂ} {x k : ℝ} (hζ : ‖ζ‖ = 1)
    (hk : 0 < k) (hk1 : k ≠ 1)
    (hkM : ∀ z : ℂ, ‖z‖ < 1 → cayleyAt ζ (G z) - x = k * (cayleyAt ζ z - x))
    (α : C(Circle, ℂ))
    (hα : ∀ s : ℝ, α (Circle.exp (2 * Real.pi * s)) = hqMap |Real.log k| (cayleyAt ζ (Γ s) - x)) :
    (0 : ℂ) ∈ filledHull (range α) := by
  have hΓd : ∀ s, ‖(Γ s : ℂ)‖ < 1 := fun s => mem_ball_zero_iff.1 (Γ s).2
  have hL0 : Real.log k ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hk hk1
  have hℓ0 : ((|Real.log k| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (abs_pos.2 hL0).ne'
  by_contra h0
  have hK : IsCompact (range α) := isCompact_range α.continuous
  have hlog :=
    (hasContinuousLogOn_sub_iff_notMem_filledHull (a := 0) hK.isClosed hK.isBounded).2 h0
  obtain ⟨L, hLc, hLe⟩ := hasContinuousLogOn_iff.1 hlog
  set f₀ : ℝ → ℂ := fun s => cayleyAt ζ (Γ s) - x with hf₀
  have hf₀im : ∀ s, 0 < (f₀ s).im := fun s => cayleyAt_sub_im_pos hζ (hΓd s) x
  have hf₀c : Continuous f₀ := (continuous_cayleyAt_disc hζ Γ).sub continuous_const
  have he : Continuous fun s : ℝ => Circle.exp (2 * Real.pi * s) := by fun_prop
  -- the two logarithms
  let u : ℝ → ℂ := fun s => L (α (Circle.exp (2 * Real.pi * s)))
  let v : ℝ → ℂ := fun s => 2 * Real.pi * I * log (f₀ s) / ((|Real.log k| : ℝ) : ℂ)
  have hu : Continuous u :=
    hLc.comp_continuous (α.continuous.comp he) fun s => mem_range_self _
  have hv : Continuous v := by
    refine continuous_iff_continuousAt.2 fun s => ?_
    have := (continuousAt_clog (show f₀ s ∈ slitPlane from Or.inr (hf₀im s).ne')).comp
      hf₀c.continuousAt
    exact (continuousAt_const.mul this).div_const _
  have huv : ∀ s, Complex.exp (u s) = Complex.exp (v s) := fun s => by
    have h1 := hLe _ (mem_range_self (Circle.exp (2 * Real.pi * s)))
    simp only [sub_zero] at h1
    show Complex.exp (L _) = _
    rw [h1, hα]; rfl
  obtain ⟨m, hm⟩ := exists_int_forall_eq_add_of_exp_eq hu hv huv
  -- `u` is periodic, `v` is not
  have hup : u 1 = u 0 := by
    show L (α (Circle.exp (2 * Real.pi * 1))) = L (α (Circle.exp (2 * Real.pi * 0)))
    rw [mul_one, mul_zero, Circle.exp_two_pi, Circle.exp_zero]
  have hvp : v 1 - v 0 = 2 * Real.pi * I * Real.log k / ((|Real.log k| : ℝ) : ℂ) := by
    have h1 : f₀ 1 = k * f₀ 0 := by
      have := cayleyAt_shift_int hGΓ hk hkM 0 1
      simpa using this
    have h0' : f₀ 0 ≠ 0 := ne_zero_of_mem_upperHalf' (hf₀im 0)
    show 2 * Real.pi * I * log (f₀ 1) / ((|Real.log k| : ℝ) : ℂ) -
      2 * Real.pi * I * log (f₀ 0) / ((|Real.log k| : ℝ) : ℂ) = _
    rw [h1, log_ofReal_mul hk h0']
    ring
  have hzero : v 1 - v 0 = 0 := by
    rw [hm 1, hm 0, hup]; ring
  rw [hvp] at hzero
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have hL0' : (Real.log k : ℂ) ≠ 0 := by exact_mod_cast hL0
  rw [div_eq_zero_iff] at hzero
  rcases hzero with h | h
  · exact mul_ne_zero hpi hL0' h
  · exact hℓ0 h


end Thurston.MS.IsHoloDiscCover

namespace Thurston

/-- **Disjoint Jordan curves around a common point are nested.** If two disjoint Jordan curves
both enclose `p` (in their filled hulls), one lies inside the other. -/
theorem jordan_nested_of_disjoint {C₁ C₂ : Set ℂ} (h₁ : IsJordanCurve C₁) (h₂ : IsJordanCurve C₂)
    (hdisj : Disjoint C₁ C₂) {p : ℂ} (hp₁ : p ∈ filledHull C₁) (hp₂ : p ∈ filledHull C₂) :
    C₂ ⊆ filledHull C₁ \ C₁ ∨ C₁ ⊆ filledHull C₂ \ C₂ := by
  obtain ⟨y, hy⟩ := h₂.nonempty
  have hyC₁ : y ∉ C₁ := fun h => disjoint_left.1 hdisj h hy
  have hcc : C₂ ⊆ connectedComponentIn C₁ᶜ y :=
    h₂.isConnected.isPreconnected.subset_connectedComponentIn hy
      (fun z hz hz1 => disjoint_left.1 hdisj hz1 hz)
  rcases h₁.connectedComponentIn_eq_filledHull_sdiff_or_compl hyC₁ with h | h
  · exact Or.inl (h ▸ hcc)
  · right
    have hout : C₂ ⊆ (filledHull C₁)ᶜ := h ▸ hcc
    have hfh : IsPreconnected (filledHull C₁) := by
      rw [← h₁.closure_filledHull_sdiff]
      exact h₁.isConnected_filledHull_sdiff.isPreconnected.closure
    have hpC₂ : p ∉ C₂ := fun hpc => hout hpc hp₁
    have hsub : filledHull C₁ ⊆ connectedComponentIn C₂ᶜ p :=
      hfh.subset_connectedComponentIn hp₁ (fun z hz hzc => hout hzc hz)
    rw [← h₂.filledHull_sdiff_eq_connectedComponentIn ⟨hp₂, hpC₂⟩] at hsub
    exact (subset_filledHull (K := C₁)).trans hsub

/-- Points strictly inside a Jordan curve in a closed ball lie in the open ball. -/
theorem norm_lt_of_mem_inside {C : Set ℂ} (hC : IsJordanCurve C) {r : ℝ}
    (hCr : C ⊆ closedBall 0 r) {w : ℂ} (hw : w ∈ filledHull C \ C) : ‖w‖ < r := by
  have hfh : filledHull C ⊆ closedBall 0 r :=
    (filledHull_subset_closedConvexHull hC.nonempty).trans
      (closedConvexHull_min hCr (convex_closedBall 0 r) isClosed_closedBall)
  rw [← hC.interior_filledHull] at hw
  have := interior_mono hfh hw
  rw [interior_closedBall _ (by
    rintro rfl
    obtain ⟨y, hy⟩ := hC.nonempty
    have h1 := hCr hy
    have h2 : C ⊆ {0} := fun z hz => by
      have := hCr hz; rw [mem_closedBall, dist_zero_right] at this
      exact norm_le_zero_iff.1 this
    exact hC.not_subsingleton (Set.subsingleton_singleton.anti h2))] at this
  simpa using this

/-- **A rotation cannot move a Jordan curve around `0` off itself.** -/
theorem false_of_rotation_disjoint {C : Set ℂ} (hC : IsJordanCurve C) (h0 : (0 : ℂ) ∈ filledHull C)
    {u : ℂ} (hu : ‖u‖ = 1) (hdisj : Disjoint C ((fun w => u * w) '' C)) : False := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  set R : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ u hu0
  have hRC : (fun w => u * w) '' C = R '' C := rfl
  have hJ : IsJordanCurve (R '' C) := hC.image_homeomorph R
  have h0' : (0 : ℂ) ∈ filledHull (R '' C) := by
    rw [← image_filledHull]; exact ⟨0, h0, by simp [R]⟩
  -- the point of maximal modulus
  obtain ⟨w₀, hw₀, hmax⟩ := hC.isCompact.exists_isMaxOn hC.nonempty
    (continuous_norm.continuousOn)
  set r := ‖w₀‖
  have hCr : C ⊆ closedBall 0 r := fun w hw => by
    rw [mem_closedBall, dist_zero_right]; exact hmax hw
  have hRCr : R '' C ⊆ closedBall 0 r := by
    rintro _ ⟨w, hw, rfl⟩
    rw [mem_closedBall, dist_zero_right]
    show ‖u * w‖ ≤ r
    rw [norm_mul, hu, one_mul]; exact hmax hw
  rw [hRC] at hdisj
  rcases jordan_nested_of_disjoint hC hJ hdisj h0 h0' with h | h
  · have := norm_lt_of_mem_inside hC hCr (h ⟨w₀, hw₀, rfl⟩)
    simp [R, norm_mul, hu, r] at this
  · have := norm_lt_of_mem_inside hJ hRCr (h hw₀)
    exact lt_irrefl _ this

end Thurston
