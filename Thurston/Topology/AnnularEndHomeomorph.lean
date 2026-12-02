module

public import Thurston.Modulus.CurveModulus

@[expose] public section

/-! # A punctured disc coordinate on an annular end -/

open Set Function Complex LiZhongQC

noncomputable section

namespace Thurston

/-- Reparametrize an open annulus by a punctured disc. Near the
inner side the reparametrization is exactly complex inversion and
near the outer side its radius tends to the outer radius. -/
theorem exists_annular_end_homeomorph {a c b : ℝ} (ha : 0 < a) (hac : a < c) (hcb : c < b) :
    ∃ e : ↥(annulus 0 1) ≃ₜ ↥(annulus a b),
      (∀ z : ↥(annulus 0 1), ‖(e z : ℂ)‖ = min (a / ‖(z : ℂ)‖)
        (b - ((b - c) / 2) * ‖(z : ℂ)‖)) ∧
      ∀ z : ↥(annulus 0 1), ‖(e z : ℂ)‖ < c → (e z : ℂ) = (a : ℂ) / (z : ℂ) := by
  let k := (b - c) / 2
  have hk : 0 < k := by dsimp [k]; linarith
  have hkb : c < b - k := by dsimp [k]; linarith
  let S (t : ℝ) := min (a / t) (b - k * t)
  let T (r : ℝ) := min (a / r) ((b - r) / k)
  have hS (t : ℝ) (ht : 0 < t ∧ t < 1) : a < S t ∧ S t < b := by
    change a < min (a / t) (b - k * t) ∧ min (a / t) (b - k * t) < b
    refine ⟨lt_min ((lt_div_iff₀ ht.1).2 ?_) ?_, (min_le_right _ _).trans_lt ?_⟩
    · simpa only [mul_one] using mul_lt_mul_of_pos_left ht.2 ha
    · have := mul_lt_mul_of_pos_left ht.2 hk
      linarith
    · exact sub_lt_self _ (mul_pos hk ht.1)
  have hT (r : ℝ) (hr : a < r ∧ r < b) : 0 < T r ∧ T r < 1 := by
    have hr₀ := ha.trans hr.1
    exact ⟨lt_min (div_pos ha hr₀) (div_pos (sub_pos.2 hr.2) hk),
      (min_le_left _ _).trans_lt ((div_lt_one hr₀).2 hr.1)⟩
  have hTS (t : ℝ) (ht : 0 < t ∧ t < 1) : T (S t) = t := by
    have hy := ha.trans (hS t ht).1
    rcases le_total (a / t) (b - k * t) with h | h
    · have he : S t = a / t := min_eq_left h
      have h₁ : a / S t = t := by rw [he]; field_simp [ha.ne', ht.1.ne']
      have h₂ : t ≤ (b - S t) / k := (le_div_iff₀ hk).2 (by rw [he]; linarith)
      change min (a / S t) ((b - S t) / k) = t
      rw [h₁, min_eq_left h₂]
    · have he : S t = b - k * t := min_eq_right h
      have h₁ : t ≤ a / S t := (le_div_iff₀ hy).2 (by
        rw [he]
        simpa only [mul_comm] using (le_div_iff₀ ht.1).1 h)
      have h₂ : (b - S t) / k = t := by rw [he]; field_simp <;> ring
      change min (a / S t) ((b - S t) / k) = t
      rw [h₂, min_eq_right h₁]
  have hST (r : ℝ) (hr : a < r ∧ r < b) : S (T r) = r := by
    have hy := (hT r hr).1
    have hr₀ := ha.trans hr.1
    rcases le_total (a / r) ((b - r) / k) with h | h
    · have he : T r = a / r := min_eq_left h
      have h₁ : a / T r = r := by rw [he]; field_simp [ha.ne', hr₀.ne']
      have h₂ : r ≤ b - k * T r := by
        rw [he]
        linarith [(le_div_iff₀ hk).1 h]
      change min (a / T r) (b - k * T r) = r
      rw [h₁, min_eq_left h₂]
    · have he : T r = (b - r) / k := min_eq_right h
      have h₁ : r ≤ a / T r := (le_div_iff₀ hy).2 (by
        rw [he]
        simpa only [mul_comm] using (le_div_iff₀ hr₀).1 h)
      have h₂ : b - k * T r = r := by rw [he]; field_simp <;> ring
      change min (a / T r) (b - k * T r) = r
      rw [h₂, min_eq_right h₁]
  let F (z : ℂ) := ((S ‖z‖ * ‖z‖ : ℝ) : ℂ) / z
  let G (z : ℂ) := ((T ‖z‖ * ‖z‖ : ℝ) : ℂ) / z
  have hFn (z : ℂ) (hz : z ∈ annulus 0 1) : ‖F z‖ = S ‖z‖ := by
    have hs := ha.trans (hS _ hz).1
    dsimp only [F]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hs.le hz.1.le),
      mul_div_cancel_right₀ _ hz.1.ne']
  have hGn (z : ℂ) (hz : z ∈ annulus a b) : ‖G z‖ = T ‖z‖ := by
    have hs := (hT _ hz).1
    have hz₀ := ha.trans hz.1
    dsimp only [G]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hs.le hz₀.le),
      mul_div_cancel_right₀ _ hz₀.ne']
  have hFM : MapsTo F (annulus 0 1) (annulus a b) := by
    intro z hz
    change a < ‖F z‖ ∧ ‖F z‖ < b
    rw [hFn z hz]
    exact hS _ hz
  have hGM : MapsTo G (annulus a b) (annulus 0 1) := by
    intro z hz
    change 0 < ‖G z‖ ∧ ‖G z‖ < 1
    rw [hGn z hz]
    exact hT _ hz
  have hGF : LeftInvOn G F (annulus 0 1) := by
    intro z hz
    have hz₀ : z ≠ 0 := norm_pos_iff.1 hz.1
    have hS₀ : S ‖z‖ ≠ 0 := (ha.trans (hS _ hz).1).ne'
    change ((T ‖F z‖ * ‖F z‖ : ℝ) : ℂ) / F z = z
    rw [hFn z hz, hTS _ hz]
    dsimp only [F]
    push_cast
    have hS' : ((S ‖z‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hS₀
    have hZ' : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hz.1.ne'
    field_simp [hS', hZ', hz₀] <;> ring
  have hFG : LeftInvOn F G (annulus a b) := by
    intro z hz
    have hz₀ : z ≠ 0 := norm_pos_iff.1 (ha.trans hz.1)
    have hT₀ : T ‖z‖ ≠ 0 := (hT _ hz).1.ne'
    change ((S ‖G z‖ * ‖G z‖ : ℝ) : ℂ) / G z = z
    rw [hGn z hz, hST _ hz]
    dsimp only [G]
    push_cast
    have hT' : ((T ‖z‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hT₀
    have hZ' : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ha.trans hz.1).ne'
    field_simp [hT', hZ', hz₀] <;> ring
  have hFc : ContinuousOn F (annulus 0 1) := by
    have hS' : ContinuousOn (fun z : ℂ => S ‖z‖) (annulus 0 1) := by
      exact continuous_min.comp_continuousOn
        ((continuousOn_const.div continuous_norm.continuousOn
          (fun _ (hz : _ ∈ annulus 0 1) => hz.1.ne')).prodMk
          (continuous_const.sub (continuous_const.mul continuous_norm)).continuousOn)
    exact ((continuous_ofReal.comp_continuousOn (hS'.mul continuous_norm.continuousOn))).div
      continuousOn_id fun _ hz => norm_pos_iff.1 hz.1
  have hGc : ContinuousOn G (annulus a b) := by
    have hT' : ContinuousOn (fun z : ℂ => T ‖z‖) (annulus a b) := by
      exact continuous_min.comp_continuousOn
        ((continuousOn_const.div continuous_norm.continuousOn
          (fun _ (hz : _ ∈ annulus a b) => (ha.trans hz.1).ne')).prodMk
          ((continuous_const.sub continuous_norm).div_const _).continuousOn)
    exact ((continuous_ofReal.comp_continuousOn (hT'.mul continuous_norm.continuousOn))).div
      continuousOn_id fun _ hz => norm_pos_iff.1 (ha.trans hz.1)
  let e : ↥(annulus 0 1) ≃ₜ ↥(annulus a b) :=
    { toFun := fun z => ⟨F z, hFM z.2⟩
      invFun := fun z => ⟨G z, hGM z.2⟩
      left_inv := fun z => Subtype.ext (hGF z.2)
      right_inv := fun z => Subtype.ext (hFG z.2)
      continuous_toFun := (continuousOn_iff_continuous_domRestrict.1 hFc).subtype_mk _
      continuous_invFun := (continuousOn_iff_continuous_domRestrict.1 hGc).subtype_mk _ }
  refine ⟨e, fun z => hFn z z.2, ?_⟩
  intro z hz
  change ‖F z‖ < c at hz
  rw [hFn z z.2] at hz
  have hForce : a / ‖(z : ℂ)‖ ≤ b - k * ‖(z : ℂ)‖ := by
    by_contra! h
    rw [show S ‖(z : ℂ)‖ = b - k * ‖(z : ℂ)‖ from min_eq_right h.le] at hz
    have hz₁ := z.2.2
    have := mul_lt_mul_of_pos_left hz₁ hk
    linarith
  change ((S ‖(z : ℂ)‖ * ‖(z : ℂ)‖ : ℝ) : ℂ) / (z : ℂ) = (a : ℂ) / (z : ℂ)
  rw [show S ‖(z : ℂ)‖ = a / ‖(z : ℂ)‖ from min_eq_left hForce, div_mul_cancel₀ _ z.2.1.ne']

end Thurston
