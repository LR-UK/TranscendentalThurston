module

public import Thurston.Topology.AnnulusLift

@[expose] public section

/-! # An embedded annulus in the round annular cover (band route A, packaging)

Let `E` be a strip lift of an embedded annulus `e` (`exists_strip_lift`) with dilation deck element
`N ∘ G = kN`. Put `ℓ = |log k|` and `F(w) = hqMap ℓ (N(E w))` on the log-strip `T`.

* `cayleyAt_strip_shift`: `N(E(w + 2πij)) = k^j N(E w)` for every integer `j`.
* `stripMap_eq_of_exp_eq`: `F w = F w'` whenever `exp w = exp w'`, so `F` descends to the annulus.
* `stripMap_injective`: if `e` is injective on the annulus, then `F w = F w'` implies
  `exp w = exp w'`.
-/

open Set Metric Complex Topology Filter
open scoped Manifold

noncomputable section

namespace Thurston.MS.IsHoloDiscCover

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {A : Set X} {π : ℂ → X}

theorem logStrip_add_int {r₁ r₂ : ℝ} {w : ℂ} (hw : w ∈ logStrip r₁ r₂) (j : ℤ) :
    w + 2 * Real.pi * I * j ∈ logStrip r₁ r₂ := by
  have hre : (w + 2 * Real.pi * I * j).re = w.re := by simp
  show Real.log r₁ < _ ∧ _ < Real.log r₂
  rw [hre]; exact hw

/-- **Integer shifts of the strip lift in Cayley coordinates.** -/
theorem cayleyAt_strip_shift {r₁ r₂ : ℝ} {E G : ℂ → ℂ}
    (hE : ∀ w ∈ logStrip r₁ r₂, ‖E w‖ < 1)
    (hEG : ∀ w ∈ logStrip r₁ r₂, E (w + 2 * Real.pi * I) = G (E w)) {ζ : ℂ} {x k : ℝ}
    (hk : 0 < k) (hkM : ∀ z : ℂ, ‖z‖ < 1 → cayleyAt ζ (G z) - x = k * (cayleyAt ζ z - x))
    {w : ℂ} (hw : w ∈ logStrip r₁ r₂) (j : ℤ) :
    cayleyAt ζ (E (w + 2 * Real.pi * I * j)) - x = (k : ℂ) ^ j * (cayleyAt ζ (E w) - x) := by
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hstep : ∀ u ∈ logStrip r₁ r₂,
      cayleyAt ζ (E (u + 2 * Real.pi * I)) - x = k * (cayleyAt ζ (E u) - x) := fun u hu => by
    rw [hEG u hu, hkM _ (hE u hu)]
  have hnat : ∀ n : ℕ, cayleyAt ζ (E (w + 2 * Real.pi * I * n)) - x =
      (k : ℂ) ^ n * (cayleyAt ζ (E w) - x) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hmem := logStrip_add_int hw n
      have e : w + 2 * Real.pi * I * ((n + 1 : ℕ) : ℂ) =
          (w + 2 * Real.pi * I * ((n : ℤ) : ℂ)) + 2 * Real.pi * I := by push_cast; ring
      rw [e, hstep _ hmem]
      have e2 : w + 2 * Real.pi * I * ((n : ℤ) : ℂ) = w + 2 * Real.pi * I * (n : ℂ) := by
        push_cast; ring
      rw [e2, ih, pow_succ]; ring
  rcases j.eq_nat_or_neg with ⟨n, rfl | rfl⟩
  · simpa using hnat n
  · -- apply the forward statement at `w - 2πin`
    have hw' : w + 2 * Real.pi * I * ((-(n : ℤ) : ℤ) : ℂ) ∈ logStrip r₁ r₂ :=
      logStrip_add_int hw _
    have hfw : ∀ m : ℕ, cayleyAt ζ (E ((w + 2 * Real.pi * I * ((-(n : ℤ) : ℤ) : ℂ)) +
        2 * Real.pi * I * m)) - x = (k : ℂ) ^ m *
          (cayleyAt ζ (E (w + 2 * Real.pi * I * ((-(n : ℤ) : ℤ) : ℂ))) - x) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hmem := logStrip_add_int hw' m
        have e : w + 2 * Real.pi * I * ((-(n : ℤ) : ℤ) : ℂ) + 2 * Real.pi * I * ((m + 1 : ℕ) : ℂ)
            = (w + 2 * Real.pi * I * ((-(n : ℤ) : ℤ) : ℂ) + 2 * Real.pi * I * ((m : ℤ) : ℂ)) +
              2 * Real.pi * I := by push_cast; ring
        rw [e, hstep _ hmem]
        have e2 : w + 2 * Real.pi * I * ((-(n : ℤ) : ℤ) : ℂ) + 2 * Real.pi * I * ((m : ℤ) : ℂ) =
            w + 2 * Real.pi * I * ((-(n : ℤ) : ℤ) : ℂ) + 2 * Real.pi * I * (m : ℂ) := by
          push_cast; ring
        rw [e2, ih, pow_succ]; ring
    have h := hfw n
    have e : w + 2 * Real.pi * I * ((-(n : ℤ) : ℤ) : ℂ) + 2 * Real.pi * I * (n : ℂ) = w := by
      push_cast; ring
    rw [e] at h
    rw [h, zpow_neg, zpow_natCast]
    field_simp

/-- The descended map on the strip. -/
def stripMap (ζ : ℂ) (x ℓ : ℝ) (E : ℂ → ℂ) (w : ℂ) : ℂ := hqMap ℓ (cayleyAt ζ (E w) - x)

/-- **The strip map descends to the annulus.** -/
theorem stripMap_eq_of_exp_eq {r₁ r₂ : ℝ} {E G : ℂ → ℂ}
    (hE : ∀ w ∈ logStrip r₁ r₂, ‖E w‖ < 1)
    (hEG : ∀ w ∈ logStrip r₁ r₂, E (w + 2 * Real.pi * I) = G (E w)) {ζ : ℂ} {x k : ℝ}
    (hζ : ‖ζ‖ = 1) (hk : 0 < k) (hk1 : k ≠ 1)
    (hkM : ∀ z : ℂ, ‖z‖ < 1 → cayleyAt ζ (G z) - x = k * (cayleyAt ζ z - x))
    {w w' : ℂ} (hw : w ∈ logStrip r₁ r₂) (hw' : w' ∈ logStrip r₁ r₂) (h : exp w = exp w') :
    stripMap ζ x |Real.log k| E w = stripMap ζ x |Real.log k| E w' := by
  have hℓpos : 0 < |Real.log k| := abs_pos.2 (Real.log_ne_zero_of_pos_of_ne_one hk hk1)
  obtain ⟨σ, hσ, hkσ⟩ := exists_sign_exp hk hk1
  obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 h
  have hw'm : w = w' + 2 * Real.pi * I * m := by rw [hm]; ring
  rw [stripMap, stripMap, hw'm, cayleyAt_strip_shift hE hEG hk hkM hw' m]
  have : (k : ℂ) ^ m = exp (((σ * m : ℤ) : ℂ) * |Real.log k|) := by
    rw [hkσ, ← exp_int_mul]
    congr 1
    rcases hσ with rfl | rfl <;> push_cast <;> ring
  rw [this, hqMap_dilate hℓpos _ (ne_zero_of_mem_upperHalf'
    (cayleyAt_sub_im_pos hζ (hE w' hw') x))]

/-- **The strip map is injective modulo `2πi`.** -/
theorem stripMap_injective (hπ : IsHoloDiscCover A π) {e : ℂ → X} {r₁ r₂ : ℝ} (h0 : 0 < r₁)
    (h12 : r₁ < r₂) (heinj : InjOn e (LiZhongQC.annulus r₁ r₂)) {E G : ℂ → ℂ}
    (hE : ∀ w ∈ logStrip r₁ r₂, ‖E w‖ < 1 ∧ π (E w) = e (exp w))
    (hEG : ∀ w ∈ logStrip r₁ r₂, E (w + 2 * Real.pi * I) = G (E w)) {ζ : ℂ} {x k : ℝ}
    (hζ : ‖ζ‖ = 1) (hk : 0 < k) (hk1 : k ≠ 1)
    (hkM : ∀ z : ℂ, ‖z‖ < 1 → cayleyAt ζ (G z) - x = k * (cayleyAt ζ z - x))
    {w w' : ℂ} (hw : w ∈ logStrip r₁ r₂) (hw' : w' ∈ logStrip r₁ r₂)
    (h : stripMap ζ x |Real.log k| E w = stripMap ζ x |Real.log k| E w') : exp w = exp w' := by
  have hℓpos : 0 < |Real.log k| := abs_pos.2 (Real.log_ne_zero_of_pos_of_ne_one hk hk1)
  obtain ⟨σ, hσ, hkσ⟩ := exists_sign_exp hk hk1
  have hEd : ∀ w ∈ logStrip r₁ r₂, ‖E w‖ < 1 := fun w hw => (hE w hw).1
  obtain ⟨m, hm⟩ := hqMap_eq_iff hℓpos
    (ne_zero_of_mem_upperHalf' (cayleyAt_sub_im_pos hζ (hEd w hw) x))
    (ne_zero_of_mem_upperHalf' (cayleyAt_sub_im_pos hζ (hEd w' hw') x)) h
  have hexp : exp (m * |Real.log k|) = (k : ℂ) ^ (σ * m) := by
    rw [hkσ, ← exp_int_mul]
    congr 1
    rcases hσ with rfl | rfl <;> push_cast <;> ring
  rw [hexp, ← cayleyAt_strip_shift hEd hEG hk hkM hw', sub_left_inj] at hm
  have hw'' := logStrip_add_int hw' (σ * m)
  have hEeq : E w = E (w' + 2 * Real.pi * I * ((σ * m : ℤ) : ℂ)) :=
    cayleyAt_injOn hζ (mem_ball_zero_iff.2 (hEd w hw)) (mem_ball_zero_iff.2 (hEd _ hw'')) hm
  have hπeq : e (exp w) = e (exp w') := by
    rw [← (hE w hw).2, hEeq, (hE _ hw'').2, exp_add]
    have : exp (2 * Real.pi * I * ((σ * m : ℤ) : ℂ)) = 1 := by
      rw [show (2 * Real.pi * I * ((σ * m : ℤ) : ℂ)) = ((σ * m : ℤ) : ℂ) * (2 * Real.pi * I) by
        ring]
      exact exp_int_mul_two_pi_mul_I _
    rw [this, mul_one]
  exact heinj (exp_mem_annulus h0 h12 hw) (exp_mem_annulus h0 h12 hw') hπeq

theorem differentiableAt_hqMap {ℓ : ℝ} {v : ℂ} (hv : 0 < v.im) :
    DifferentiableAt ℂ (hqMap ℓ) v := by
  unfold hqMap
  exact (((differentiableAt_const _).mul (differentiableAt_log (Or.inr hv.ne'))).div_const
    _).cexp

/-- **The strip map is holomorphic.** -/
theorem differentiableAt_stripMap (hπ : IsHoloDiscCover A π) {e : ℂ → X} {r₁ r₂ : ℝ}
    (h0 : 0 < r₁) (h12 : r₁ < r₂)
    (heh : ∀ z ∈ LiZhongQC.annulus r₁ r₂, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e z)
    {E : ℂ → ℂ} (hEc : ContinuousOn E (logStrip r₁ r₂))
    (hE : ∀ w ∈ logStrip r₁ r₂, ‖E w‖ < 1 ∧ π (E w) = e (exp w)) {ζ : ℂ} {x ℓ : ℝ}
    (hζ : ‖ζ‖ = 1) {w : ℂ} (hw : w ∈ logStrip r₁ r₂) :
    DifferentiableAt ℂ (stripMap ζ x ℓ E) w := by
  have hTo := isOpen_logStrip r₁ r₂
  have hEw := (hE w hw).1
  have hEd : DifferentiableAt ℂ E w := by
    refine hπ.differentiableAt_of_lift (hEc.continuousAt (hTo.mem_nhds hw)) hEw
      (g := fun w => e (exp w)) ?_ ?_
    · filter_upwards [hTo.mem_nhds hw] with w' hw' using (hE w' hw').2
    · exact (heh _ (exp_mem_annulus h0 h12 hw)).comp w
        (differentiableAt_exp (x := w)).mdifferentiableAt
  have hc : DifferentiableAt ℂ (fun w => cayleyAt ζ (E w) - x) w :=
    ((cayleyAt_differentiableAt (sub_ne_zero_of_norm hζ hEw)).comp w hEd).sub_const _
  exact (differentiableAt_hqMap (cayleyAt_sub_im_pos hζ hEw x)).comp w hc

/-- The annulus map `z ↦ F(log z)`. -/
def annulusMap (ζ : ℂ) (x ℓ : ℝ) (E : ℂ → ℂ) (z : ℂ) : ℂ := stripMap ζ x ℓ E (log z)

theorem log_mem_logStrip {r₁ r₂ : ℝ} {z : ℂ} (hz : z ∈ LiZhongQC.annulus r₁ r₂)
    (h0 : 0 < r₁) : log z ∈ logStrip r₁ r₂ := by
  have hz0 : 0 < ‖z‖ := h0.trans hz.1
  show Real.log r₁ < (log z).re ∧ (log z).re < Real.log r₂
  rw [log_re]
  exact ⟨Real.log_lt_log h0 hz.1, Real.log_lt_log hz0 hz.2⟩

/-- **The annulus map is holomorphic.** -/
theorem differentiableAt_annulusMap (hπ : IsHoloDiscCover A π) {e : ℂ → X} {r₁ r₂ : ℝ}
    (h0 : 0 < r₁) (h12 : r₁ < r₂)
    (heh : ∀ z ∈ LiZhongQC.annulus r₁ r₂, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e z)
    {E G : ℂ → ℂ} (hEc : ContinuousOn E (logStrip r₁ r₂))
    (hE : ∀ w ∈ logStrip r₁ r₂, ‖E w‖ < 1 ∧ π (E w) = e (exp w))
    (hEG : ∀ w ∈ logStrip r₁ r₂, E (w + 2 * Real.pi * I) = G (E w)) {ζ : ℂ} {x k : ℝ}
    (hζ : ‖ζ‖ = 1) (hk : 0 < k) (hk1 : k ≠ 1)
    (hkM : ∀ z : ℂ, ‖z‖ < 1 → cayleyAt ζ (G z) - x = k * (cayleyAt ζ z - x))
    {z : ℂ} (hz : z ∈ LiZhongQC.annulus r₁ r₂) :
    DifferentiableAt ℂ (annulusMap ζ x |Real.log k| E) z := by
  have hAo : IsOpen (LiZhongQC.annulus r₁ r₂) := LiZhongQC.isOpen_annulus r₁ r₂
  have hEd : ∀ w ∈ logStrip r₁ r₂, ‖E w‖ < 1 := fun w hw => (hE w hw).1
  -- a local holomorphic logarithm `L` near `z`
  obtain ⟨L, hLd, hLexp⟩ : ∃ L : ℂ → ℂ, DifferentiableAt ℂ L z ∧
      ∀ᶠ z' in 𝓝 z, exp (L z') = z' ∧ (L z').re = Real.log ‖z'‖ := by
    by_cases hs : z ∈ slitPlane
    · refine ⟨log, differentiableAt_log hs, ?_⟩
      have hz0 : z ≠ 0 := slitPlane_ne_zero hs
      filter_upwards [isOpen_ne.mem_nhds hz0] with z' hz'
      exact ⟨exp_log hz', log_re z'⟩
    · have hz0 : z ≠ 0 := fun h => by
        have := hz.1; rw [h, norm_zero] at this; linarith
      have hns : -z ∈ slitPlane := by
        rw [mem_slitPlane_iff] at hs ⊢
        push Not at hs
        left
        rcases hs with ⟨hre, him⟩
        have : z.re ≠ 0 := fun h => hz0 (Complex.ext h him)
        simp only [neg_re]; exact neg_pos.2 (lt_of_le_of_ne hre this)
      refine ⟨fun z' => log (-z') + Real.pi * I,
        ((differentiableAt_log hns).comp z differentiableAt_id.neg).add_const _, ?_⟩
      filter_upwards [isOpen_ne.mem_nhds hz0] with z' hz'
      refine ⟨?_, ?_⟩
      · rw [exp_add, exp_log (neg_ne_zero.2 hz'), exp_pi_mul_I]; ring
      · simp [log_re, norm_neg]
  have hLT : ∀ᶠ z' in 𝓝 z, L z' ∈ logStrip r₁ r₂ ∧ log z' ∈ logStrip r₁ r₂ ∧
      exp (L z') = exp (log z') := by
    filter_upwards [hLexp, hAo.mem_nhds hz] with z' h1 hz'
    have hz'0 : z' ≠ 0 := fun h => by
      have := hz'.1; rw [h, norm_zero] at this; linarith
    refine ⟨?_, log_mem_logStrip hz' h0, by rw [h1.1, exp_log hz'0]⟩
    have := log_mem_logStrip hz' h0
    show Real.log r₁ < (L z').re ∧ (L z').re < Real.log r₂
    rw [h1.2]; rw [← log_re]; exact this
  have hev : annulusMap ζ x |Real.log k| E =ᶠ[𝓝 z] fun z' => stripMap ζ x |Real.log k| E (L z') := by
    filter_upwards [hLT] with z' ⟨h1, h2, h3⟩
    exact stripMap_eq_of_exp_eq hEd hEG hζ hk hk1 hkM h2 h1 h3.symm
  have hLz : L z ∈ logStrip r₁ r₂ := hLT.self_of_nhds.1
  refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
  exact (differentiableAt_stripMap hπ h0 h12 heh hEc hE hζ hLz).comp z hLd

/-- **The annulus map is injective.** -/
theorem injOn_annulusMap (hπ : IsHoloDiscCover A π) {e : ℂ → X} {r₁ r₂ : ℝ} (h0 : 0 < r₁)
    (h12 : r₁ < r₂) (heinj : InjOn e (LiZhongQC.annulus r₁ r₂)) {E G : ℂ → ℂ}
    (hE : ∀ w ∈ logStrip r₁ r₂, ‖E w‖ < 1 ∧ π (E w) = e (exp w))
    (hEG : ∀ w ∈ logStrip r₁ r₂, E (w + 2 * Real.pi * I) = G (E w)) {ζ : ℂ} {x k : ℝ}
    (hζ : ‖ζ‖ = 1) (hk : 0 < k) (hk1 : k ≠ 1)
    (hkM : ∀ z : ℂ, ‖z‖ < 1 → cayleyAt ζ (G z) - x = k * (cayleyAt ζ z - x)) :
    InjOn (annulusMap ζ x |Real.log k| E) (LiZhongQC.annulus r₁ r₂) := by
  intro z hz z' hz' h
  have hz0 : z ≠ 0 := fun h' => by have := hz.1; rw [h', norm_zero] at this; linarith
  have hz'0 : z' ≠ 0 := fun h' => by have := hz'.1; rw [h', norm_zero] at this; linarith
  have := stripMap_injective hπ h0 h12 heinj hE hEG hζ hk hk1 hkM (log_mem_logStrip hz h0)
    (log_mem_logStrip hz' h0) h
  rwa [exp_log hz0, exp_log hz'0] at this

/-- The annulus map takes values in the round annulus. -/
theorem annulusMap_mem {r₁ r₂ : ℝ} (h0 : 0 < r₁) {E : ℂ → ℂ}
    (hEd : ∀ w ∈ logStrip r₁ r₂, ‖E w‖ < 1) {ζ : ℂ} {x k : ℝ} (hζ : ‖ζ‖ = 1) (hk : 0 < k)
    (hk1 : k ≠ 1) {z : ℂ} (hz : z ∈ LiZhongQC.annulus r₁ r₂) :
    annulusMap ζ x |Real.log k| E z ∈ dilAnnulus |Real.log k| :=
  hqMap_mem (abs_pos.2 (Real.log_ne_zero_of_pos_of_ne_one hk hk1))
    (cayleyAt_sub_im_pos hζ (hEd _ (log_mem_logStrip hz h0)) x)

end Thurston.MS.IsHoloDiscCover
