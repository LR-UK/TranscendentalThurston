module

public import Thurston.Topology.DeckLine

@[expose] public section

/-! # Transport of the two ends and Cayley coordinate of an axis -/

open Set Filter Metric Complex Topology

namespace Thurston

private theorem norm_diskAutPlus_boundary {g : ℂ → ℂ} (hg : IsDiskAutPlus g)
    {z : ℂ} (hz : ‖z‖ = 1) : ‖g z‖ = 1 := by
  obtain ⟨lam, a, hl, ha, h⟩ := hg
  rw [h, norm_mul, hl, diskAut_norm_eq_one a z ha hz, one_mul]

private theorem cayleyAt_centered_of_fixes_upper
    {g : ℂ → ℂ} (hg : IsDiskAutPlus g) {ζ : ℂ} (hζ : ‖ζ‖ = 1) (hfix : g ζ = ζ)
    (x : ℝ) :
    ∃ y k : ℝ, 0 < k ∧ g (cayleyLow ζ x) = cayleyLow ζ y ∧
      ∀ z : ℂ, ‖z‖ < 1 →
        cayleyAt ζ (g z) - y = k * (cayleyAt ζ z - x) := by
  have hgform := hg
  obtain ⟨lam, a, hlam, ha, hform⟩ := hgform
  have hζ₀ : ζ ≠ 0 := norm_ne_zero_iff.1 (by rw [hζ]; norm_num)
  have hP : star a * ζ ^ 2 + (lam - 1) * ζ - lam * a = 0 := by
    rw [hform, diskAut, mul_div_assoc', div_eq_iff (diskAut_denom_ne_zero a ζ ha hζ.le)] at hfix
    linear_combination hfix
  have hκ₀ : lam + star a * ζ ≠ 0 := by
    intro h
    have hz : ‖star a * ζ‖ = ‖-lam‖ := congrArg norm (by linear_combination h)
    rw [norm_mul, norm_star, norm_neg, hlam, hζ, mul_one] at hz
    exact ha.ne hz
  let κ := (1 - star a * ζ) / (lam + star a * ζ)
  let β := κ * I - I + 2 * I * ζ * star a / (lam + star a * ζ)
  have hAff (z : ℂ) (hz : ‖z‖ ≤ 1) (hne : ζ - z ≠ 0) :
      cayleyAt ζ (g z) = κ * cayleyAt ζ z + β := by
    rw [hform, diskAut]
    exact cayley_comp_eq hP (diskAut_denom_ne_zero a z ha hz) hne hκ₀ hζ₀
  let p := cayleyLow ζ x
  have hp : ‖p‖ = 1 := norm_cayleyLow hζ x
  have hpne : p ≠ ζ := cayleyLow_ne hζ x
  have hgp : ‖g p‖ = 1 := norm_diskAutPlus_boundary hg hp
  have hgpne : g p ≠ ζ := fun h => hpne
    (MS.IsHoloDiscCover.IsDiskAutPlus.injOn_closedBall hg hp.le hζ.le (h.trans hfix.symm))
  let y := (cayleyAt ζ (g p)).re
  have hy : cayleyAt ζ (g p) = (y : ℂ) :=
    Complex.ext rfl (by simpa using cayleyAt_im_eq_zero_of_norm_eq_one hζ hgp hgpne)
  have hβ : (y : ℂ) = κ * (x : ℂ) + β := by
    have he := hAff p hp.le (sub_ne_zero.2 hpne.symm)
    rw [hy, sub_eq_zero.1 (cayleyAt_cayleyLow hζ x)] at he
    exact he
  have hcenter (z : ℂ) (hz : ‖z‖ < 1) :
      cayleyAt ζ (g z) - y = κ * (cayleyAt ζ z - x) := by
    rw [hAff z hz.le (sub_ne_zero_of_norm hζ hz), hβ]
    ring
  have hκmaps (w : ℂ) (hw : 0 < w.im) : 0 < (κ * w).im := by
    let z := cayleyInv ζ x w
    have hz : ‖z‖ < 1 := norm_cayleyInv_lt hζ hw
    have hzw := cayleyAt_cayleyInv (x := x) hζ hw
    rw [← hzw, ← hcenter z hz]
    exact cayleyAt_sub_im_pos hζ (isDiskAutPlus_mapsTo_disk g hg _ hz) y
  obtain ⟨hκim, hκre⟩ := real_pos_of_mul_mem_upper hκmaps
  have hκreal : κ = (κ.re : ℂ) := Complex.ext rfl (by simp [hκim])
  refine ⟨y, κ.re, hκre, ?_, fun z hz => by rw [← hκreal]; exact hcenter z hz⟩
  exact eq_cayleyLow_of_cayleyAt_eq hζ (sub_ne_zero.2 hgpne.symm) (sub_eq_zero.2 hy)

private theorem cayleyAt_mul_left {a b c : ℂ} (ha : a ≠ 0) :
    cayleyAt (a * b) (a * c) = cayleyAt b c := by
  rw [cayleyAt, cayleyAt, ← mul_add, ← mul_sub, mul_left_comm I a (b + c),
    mul_div_mul_left _ _ ha]

/-- A disc automorphism transports a Cayley axis to the axis joining
the images of its two endpoints, with a positive rescaling of the coordinate. -/
theorem exists_cayleyAxisTransport {h : ℂ → ℂ} (hh : IsDiskAutPlus h)
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) (x : ℝ) :
    ‖h ζ‖ = 1 ∧ ∃ y k : ℝ, 0 < k ∧ h (cayleyLow ζ x) = cayleyLow (h ζ) y ∧
      ∀ z : ℂ, ‖z‖ < 1 →
        cayleyAt (h ζ) (h z) - y = k * (cayleyAt ζ z - x) := by
  have hξ : ‖h ζ‖ = 1 := norm_diskAutPlus_boundary hh hζ
  have hξ₀ : h ζ ≠ 0 := norm_ne_zero_iff.1 (by rw [hξ]; norm_num)
  let a := ζ / h ζ
  have ha : ‖a‖ = 1 := by simp [a, norm_div, hζ, hξ]
  have ha₀ : a ≠ 0 := norm_ne_zero_iff.1 (by rw [ha]; norm_num)
  have he : a * h ζ = ζ := div_mul_cancel₀ _ hξ₀
  let g (z : ℂ) := a * h z
  have hg : IsDiskAutPlus g := by
    obtain ⟨lam, b, hlam, hb, hform⟩ := hh
    refine ⟨a * lam, b, by rw [norm_mul, ha, hlam, one_mul], hb, fun z => ?_⟩
    simp only [g, hform, mul_assoc]
  obtain ⟨y, k, hk, hl, hline⟩ := cayleyAt_centered_of_fixes_upper hg hζ he x
  have hC (z : ℂ) : cayleyAt ζ (g z) = cayleyAt (h ζ) (h z) := by
    exact (congrArg (fun w => cayleyAt w (g z)) he.symm).trans (cayleyAt_mul_left ha₀)
  refine ⟨hξ, y, k, hk, ?_, fun z hz => by rw [← hC]; exact hline z hz⟩
  have hne : h (cayleyLow ζ x) ≠ h ζ := fun e => (cayleyLow_ne hζ x)
    (MS.IsHoloDiscCover.IsDiskAutPlus.injOn_closedBall hh (norm_cayleyLow hζ x).le hζ.le e)
  apply eq_cayleyLow_of_cayleyAt_eq hξ (sub_ne_zero.2 hne.symm)
  rw [← hC, hl]
  exact cayleyAt_cayleyLow hζ y

/-- A positive dilation in the coordinates of a periodic lift fixes
each ideal endpoint of that lift. -/
theorem fixed_endpoints_of_cayley_dilation
    {Γ : C(ℝ, ball (0 : ℂ) 1)} {G : ℂ → ℂ}
    (hstep : ∀ s, (Γ (s + 1) : ℂ) = G (Γ s)) {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    {x k : ℝ} (hk : 0 < k) (hk₁ : k ≠ 1)
    (hchart : ∀ z, ‖z‖ < 1 → cayleyAt ζ (G z) - x = k * (cayleyAt ζ z - x))
    {H : ℂ → ℂ} (hH : IsDiskAutPlus H) {c : ℝ} (hc : 0 < c)
    (hHchart : ∀ z, ‖z‖ < 1 → cayleyAt ζ (H z) - x = c * (cayleyAt ζ z - x)) :
    H (cayleyLow ζ x) = cayleyLow ζ x ∧ H ζ = ζ := by
  obtain ⟨t₁, t₂, h₁, h₂⟩ :=
    MS.IsHoloDiscCover.exists_line_ends hstep hζ hk hk₁ hchart
  have roundTrip (s : ℝ) : cayleyInv ζ x (cayleyAt ζ (Γ s) - x) = (Γ s : ℂ) :=
    cayleyInv_cayleyAt hζ (mem_ball_zero_iff.1 (Γ s).2)
  have shifted (s : ℝ) : cayleyInv ζ x ((c : ℂ) * (cayleyAt ζ (Γ s) - x)) = H (Γ s) := by
    have hs : ‖(Γ s : ℂ)‖ < 1 := mem_ball_zero_iff.1 (Γ s).2
    rw [← hHchart _ hs, cayleyInv_cayleyAt hζ (isDiskAutPlus_mapsTo_disk H hH _ hs)]
  have h₁' : Tendsto (fun n => ‖(c : ℂ) * (cayleyAt ζ (Γ (t₁ n)) - x)‖) atTop atTop := by
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
      using Tendsto.const_mul_atTop hc h₁
  have h₂' : Tendsto (fun n => (c : ℂ) * (cayleyAt ζ (Γ (t₂ n)) - x)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := (c : ℂ))).mul h₂
  have hUpper := (tendsto_cayleyInv_of_norm_tendsto (x := x) hζ h₁).congr (fun n => roundTrip (t₁ n))
  have hLower := (tendsto_cayleyInv_zero (ζ := ζ) (x := x) h₂).congr (fun n => roundTrip (t₂ n))
  have hUpper' := (tendsto_cayleyInv_of_norm_tendsto (x := x) hζ h₁').congr (fun n => shifted (t₁ n))
  have hLower' := (tendsto_cayleyInv_zero (ζ := ζ) (x := x) h₂').congr (fun n => shifted (t₂ n))
  refine ⟨tendsto_nhds_unique ?_ hLower', tendsto_nhds_unique ?_ hUpper'⟩
  · have h : Tendsto H (𝓝 (cayleyLow ζ x)) (𝓝 (H (cayleyLow ζ x))) :=
      IsDiskAutPlus.continuousAt hH (norm_cayleyLow hζ x).le
    exact h.comp hLower
  · have h : Tendsto H (𝓝 ζ) (𝓝 (H ζ)) := IsDiskAutPlus.continuousAt hH hζ.le
    exact h.comp hUpper

theorem fixed_endpoints_of_dilation_lift
    {Γ : C(ℝ, ball (0 : ℂ) 1)} {G : ℂ → ℂ} (hG : IsDiskAutPlus G)
    (hstep : ∀ s, (Γ (s + 1) : ℂ) = G (Γ s)) {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    {x k : ℝ} (hk : 0 < k) (hk₁ : k ≠ 1)
    (hchart : ∀ z, ‖z‖ < 1 → cayleyAt ζ (G z) - x = k * (cayleyAt ζ z - x)) :
    G (cayleyLow ζ x) = cayleyLow ζ x ∧ G ζ = ζ :=
  fixed_endpoints_of_cayley_dilation hstep hζ hk hk₁ hchart hG hk hchart

end Thurston

