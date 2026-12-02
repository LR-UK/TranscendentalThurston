module

public import Thurston.Topology.Horocycle

@[expose] public section

/-! # Sectors of the half-plane only reach the circle at the axis endpoints

In Cayley coordinates `N = cayleyAt ζ - x`, the axis of the dilations `z ↦ kz` runs from
`N⁻¹(0) = ζ₋` to `N⁻¹(∞) = ζ`. A closed sector `θ₁ ≤ arg v ≤ θ₂` with `0 < θ₁ ≤ θ₂ < π` is a
neighbourhood of this axis.

**Lemma** (`exists_nhds_arg_not_mem_sector`). Let `ξ` be a point of the unit circle other than
`ζ` with `N ξ ≠ 0` (that is, `ξ ≠ ζ₋`). Then points of the disc near `ξ` are mapped by `N` outside
the sector. `N ξ` is real (`cayleyAt_im`), and near a nonzero real number the argument of points
of `ℍ` is close to `0` or to `π`.

This is the endpoint step of the injectivity argument in band route A (`docs/BAND-PLAN.md`): a deck
translate of the axis that stays inside the sector must have its ends at `ζ` and `ζ₋`.
-/

open Set Metric Complex Topology Filter

noncomputable section

namespace Thurston

/-- The Cayley map is real on the circle away from `ζ`. -/
theorem cayleyAt_im_eq_zero_of_norm_eq_one {ζ ξ : ℂ} (hζ : ‖ζ‖ = 1) (hξ : ‖ξ‖ = 1)
    (hne : ξ ≠ ζ) : (cayleyAt ζ ξ).im = 0 := by
  rw [cayleyAt_im (normSq_eq_one_of_norm hζ) (sub_ne_zero.2 hne.symm),
    normSq_eq_one_of_norm hξ, sub_self, zero_div]

/-- **Near a boundary point other than the axis endpoints, the Cayley image leaves every closed
sector.** -/
theorem exists_nhds_arg_not_mem_sector {ζ ξ : ℂ} {x θ₁ θ₂ : ℝ} (hζ : ‖ζ‖ = 1) (hξ : ‖ξ‖ = 1)
    (hne : ξ ≠ ζ) (h0 : cayleyAt ζ ξ - x ≠ 0) (hθ₁ : 0 < θ₁) (hθ₂ : θ₂ < Real.pi) :
    ∀ᶠ z in 𝓝 ξ, ‖z‖ < 1 → arg (cayleyAt ζ z - x) ∉ Icc θ₁ θ₂ := by
  set r := cayleyAt ζ ξ - x with hr
  have hrim : r.im = 0 := by
    rw [hr, sub_im, ofReal_im, sub_zero, cayleyAt_im_eq_zero_of_norm_eq_one hζ hξ hne]
  have hc : ContinuousAt (fun z => cayleyAt ζ z - x) ξ :=
    (cayleyAt_differentiableAt (sub_ne_zero.2 hne.symm)).continuousAt.sub continuousAt_const
  rcases lt_or_gt_of_ne (show r.re ≠ 0 from fun h => h0 (Complex.ext h hrim)) with hneg | hpos
  · -- `r < 0`: arguments near `π`
    have hslit : -r ∈ slitPlane := Or.inl (by simp [hneg])
    have hargc : ContinuousAt (fun z => arg (-(cayleyAt ζ z - x))) ξ :=
      ContinuousAt.comp_of_eq (g := arg) (f := fun z => -(cayleyAt ζ z - x))
        (continuousAt_arg hslit) hc.neg rfl
    have harg0 : arg (-r) = 0 := by
      rw [arg_eq_zero_iff]; exact ⟨by simp [hneg.le], by simp [hrim]⟩
    have hev : ∀ᶠ z in 𝓝 ξ, arg (-(cayleyAt ζ z - x)) ∈ Ioo (θ₂ - Real.pi) (Real.pi) := by
      apply hargc.eventually
      show Ioo _ _ ∈ 𝓝 (arg (-(cayleyAt ζ ξ - x)))
      rw [show arg (-(cayleyAt ζ ξ - x)) = 0 from harg0]
      exact Ioo_mem_nhds (by linarith) Real.pi_pos
    filter_upwards [hev] with z hz hz1 hmem
    have him : 0 < (cayleyAt ζ z - x).im := cayleyAt_sub_im_pos hζ hz1 x
    rw [arg_neg_eq_arg_sub_pi_of_im_pos him] at hz
    linarith [hz.1, hmem.2]
  · -- `r > 0`: arguments near `0`
    have hslit : r ∈ slitPlane := Or.inl hpos
    have hargc : ContinuousAt (fun z => arg (cayleyAt ζ z - x)) ξ :=
      ContinuousAt.comp_of_eq (g := arg) (f := fun z => cayleyAt ζ z - x)
        (continuousAt_arg hslit) hc rfl
    have harg0 : arg r = 0 := by
      rw [arg_eq_zero_iff]; exact ⟨hpos.le, hrim⟩
    have hev : ∀ᶠ z in 𝓝 ξ, arg (cayleyAt ζ z - x) ∈ Iio θ₁ := by
      apply hargc.eventually
      show Iio _ ∈ 𝓝 (arg (cayleyAt ζ ξ - x))
      rw [show arg (cayleyAt ζ ξ - x) = 0 from harg0]
      exact Iio_mem_nhds hθ₁
    filter_upwards [hev] with z hz _ hmem
    exact absurd hmem.1 (not_le.2 hz)

/-- A disc automorphism is continuous on the closed disc. -/
theorem IsDiskAutPlus.continuousAt {g : ℂ → ℂ} (hg : IsDiskAutPlus g) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ContinuousAt g z := by
  obtain ⟨lam, a, -, ha, hform⟩ := hg
  have hden : 1 - star a * z ≠ 0 := by
    intro h
    have : ‖star a * z‖ < 1 := by
      rw [norm_mul, norm_star]
      calc ‖a‖ * ‖z‖ ≤ ‖a‖ * 1 := mul_le_mul_of_nonneg_left hz (norm_nonneg _)
        _ < 1 := by rw [mul_one]; exact ha
    rw [sub_eq_zero] at h
    rw [← h, norm_one] at this
    exact lt_irrefl _ this
  have : g = fun z => lam * ((z - a) / (1 - star a * z)) := funext fun z => hform z
  rw [this]
  exact continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).div
    (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) hden)

/-- A disc automorphism maps the circle to the circle. -/
theorem IsDiskAutPlus.norm_eq_one {g : ℂ → ℂ} (hg : IsDiskAutPlus g) {ξ : ℂ} (hξ : ‖ξ‖ = 1) :
    ‖g ξ‖ = 1 := by
  obtain ⟨lam, a, hlam, ha, hform⟩ := hg
  rw [hform, norm_mul, hlam, one_mul, diskAut, norm_div]
  have hξ0 : ξ ≠ 0 := by rintro rfl; simp at hξ
  have key : 1 - star a * ξ = ξ * (star ξ - star a) := by
    have : ξ * star ξ = 1 := by
      rw [Complex.star_def, mul_conj, normSq_eq_norm_sq, hξ]; norm_num
    linear_combination -this
  have hne : ξ - a ≠ 0 := by
    intro h; rw [sub_eq_zero] at h; rw [h] at hξ; linarith
  rw [key, norm_mul, hξ, one_mul, ← star_sub, norm_star, div_self (norm_ne_zero_iff.2 hne)]

/-- The inverse Cayley map tends to `ζ` at infinity. -/
theorem tendsto_cayleyInv_of_norm_tendsto {ζ : ℂ} {x : ℝ} (hζ : ‖ζ‖ = 1) {v : ℕ → ℂ}
    (hv : Tendsto (fun j => ‖v j‖) atTop atTop) :
    Tendsto (fun j => cayleyInv ζ x (v j)) atTop (𝓝 ζ) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hev : ∀ᶠ j in atTop, |x| + 2 < ‖v j‖ := hv.eventually_gt_atTop _
  have hbound : ∀ᶠ j in atTop, ‖cayleyInv ζ x (v j) - ζ‖ ≤ 2 / (‖v j‖ - |x| - 1) := by
    filter_upwards [hev] with j hj
    have hden : 0 < ‖v j‖ - |x| - 1 := by linarith
    have hlow : ‖v j‖ - |x| - 1 ≤ ‖v j + x + I‖ := by
      have h1 := norm_sub_norm_le (v j) (-(x : ℂ) - I)
      have h2 : ‖-(x : ℂ) - I‖ ≤ |x| + 1 := by
        calc ‖-(x : ℂ) - I‖ ≤ ‖-(x : ℂ)‖ + ‖I‖ := norm_sub_le _ _
          _ = |x| + 1 := by simp
      have h3 : v j - (-(x : ℂ) - I) = v j + x + I := by ring
      rw [h3] at h1; linarith
    have hne : v j + x + I ≠ 0 := by
      intro h; rw [h, norm_zero] at hlow; linarith
    have heq : cayleyInv ζ x (v j) - ζ = ζ * (-2 * I) / (v j + x + I) := by
      rw [cayleyInv]; field_simp; ring
    rw [heq, norm_div, norm_mul, hζ, one_mul]
    have : ‖(-2 * I : ℂ)‖ = 2 := by simp
    rw [this]
    exact div_le_div_of_nonneg_left (by norm_num) hden hlow
  refine squeeze_zero' (Eventually.of_forall fun j => norm_nonneg _) hbound ?_
  have : Tendsto (fun j => ‖v j‖ - |x| - 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _ hv)
  exact this.const_div_atTop 2

/-- **A deck translate of the axis that stays in a sector has its upper end at an axis
endpoint.** If `h` is a disc automorphism and the points `h(N⁻¹(v_j))` with `|v_j| → ∞` all lie in
the sector `θ₁ ≤ arg N ≤ θ₂`, then `h(ζ) = ζ` or `N(h ζ) = 0`. -/
theorem deck_endpoint_of_sector {ζ : ℂ} {x θ₁ θ₂ : ℝ} (hζ : ‖ζ‖ = 1) {h : ℂ → ℂ}
    (hh : IsDiskAutPlus h) {v : ℕ → ℂ} (hvim : ∀ j, 0 < (v j).im)
    (hv : Tendsto (fun j => ‖v j‖) atTop atTop) (hθ₁ : 0 < θ₁) (hθ₂ : θ₂ < Real.pi)
    (hsec : ∀ j, arg (cayleyAt ζ (h (cayleyInv ζ x (v j))) - x) ∈ Icc θ₁ θ₂) :
    h ζ = ζ ∨ cayleyAt ζ (h ζ) - x = 0 := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨hne, h0⟩ := hcon
  have hξ := IsDiskAutPlus.norm_eq_one hh hζ
  have hev := exists_nhds_arg_not_mem_sector (x := x) hζ hξ hne h0 hθ₁ hθ₂
  have ht : Tendsto (fun j => h (cayleyInv ζ x (v j))) atTop (𝓝 (h ζ)) :=
    (IsDiskAutPlus.continuousAt hh hζ.le).tendsto.comp (tendsto_cayleyInv_of_norm_tendsto hζ hv)
  obtain ⟨j, hj⟩ := (ht.eventually hev).exists
  exact hj (isDiskAutPlus_mapsTo_disk h hh _ (norm_cayleyInv_lt hζ (hvim j))) (hsec j)

/-- **Endpoint lemma, general form.** If `h(N⁻¹(v_j))` lie in a sector and `N⁻¹(v_j) → ξ` on the
circle, then `h ξ = ζ` or `N(h ξ) = 0`. -/
theorem deck_endpoint_of_tendsto {ζ ξ : ℂ} {x θ₁ θ₂ : ℝ} (hζ : ‖ζ‖ = 1) (hξ : ‖ξ‖ = 1)
    {h : ℂ → ℂ} (hh : IsDiskAutPlus h) {v : ℕ → ℂ} (hvim : ∀ j, 0 < (v j).im)
    (hv : Tendsto (fun j => cayleyInv ζ x (v j)) atTop (𝓝 ξ)) (hθ₁ : 0 < θ₁)
    (hθ₂ : θ₂ < Real.pi)
    (hsec : ∀ j, arg (cayleyAt ζ (h (cayleyInv ζ x (v j))) - x) ∈ Icc θ₁ θ₂) :
    h ξ = ζ ∨ cayleyAt ζ (h ξ) - x = 0 := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨hne, h0⟩ := hcon
  have hev := exists_nhds_arg_not_mem_sector (x := x) hζ (IsDiskAutPlus.norm_eq_one hh hξ) hne h0
    hθ₁ hθ₂
  have ht : Tendsto (fun j => h (cayleyInv ζ x (v j))) atTop (𝓝 (h ξ)) :=
    (IsDiskAutPlus.continuousAt hh hξ.le).tendsto.comp hv
  obtain ⟨j, hj⟩ := (ht.eventually hev).exists
  exact hj (isDiskAutPlus_mapsTo_disk h hh _ (norm_cayleyInv_lt hζ (hvim j))) (hsec j)

/-- The lower endpoint of the axis: `ζ₋ = N⁻¹(0)`. -/
def cayleyLow (ζ : ℂ) (x : ℝ) : ℂ := cayleyInv ζ x 0

theorem norm_cayleyLow {ζ : ℂ} (hζ : ‖ζ‖ = 1) (x : ℝ) : ‖cayleyLow ζ x‖ = 1 := by
  have hne : (0 : ℂ) + x + I ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this
  rw [cayleyLow, cayleyInv, norm_div, norm_mul, hζ, one_mul, div_eq_one_iff_eq
    (norm_ne_zero_iff.2 hne)]
  have h1 : (0 : ℂ) + x - I = (starRingEnd ℂ) ((0 : ℂ) + x + I) := by
    simp [Complex.ext_iff]
  rw [h1, Complex.norm_conj]

theorem cayleyLow_ne {ζ : ℂ} (hζ : ‖ζ‖ = 1) (x : ℝ) : cayleyLow ζ x ≠ ζ := by
  have hζ0 : ζ ≠ 0 := by rintro rfl; simp at hζ
  have hne : (0 : ℂ) + x + I ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this
  intro h
  rw [cayleyLow, cayleyInv, div_eq_iff hne] at h
  have : ζ * (2 * I) = 0 := by linear_combination -h
  simp [hζ0, I_ne_zero] at this

/-- The Cayley round trip off `ζ`. -/
theorem cayleyInv_cayleyAt' {ζ z : ℂ} (hζ : ‖ζ‖ = 1) (hz : ζ - z ≠ 0) (x : ℝ) :
    cayleyInv ζ x (cayleyAt ζ z - x) = z := by
  have hζ0 : ζ ≠ 0 := by rintro rfl; simp at hζ
  rw [cayleyInv, sub_add_cancel, cayleyAt]
  have h1 : I * (ζ + z) / (ζ - z) + I = I * (2 * ζ) / (ζ - z) := by field_simp; ring
  have h2 : I * (ζ + z) / (ζ - z) - I = I * (2 * z) / (ζ - z) := by field_simp; ring
  rw [h1, h2]
  field_simp

/-- `N` vanishes away from `ζ` exactly at `ζ₋`. -/
theorem eq_cayleyLow_of_cayleyAt_eq {ζ w : ℂ} (hζ : ‖ζ‖ = 1) (hw : ζ - w ≠ 0) {x : ℝ}
    (h : cayleyAt ζ w - x = 0) : w = cayleyLow ζ x := by
  rw [← cayleyInv_cayleyAt' hζ hw x, h]; rfl

theorem cayleyAt_cayleyLow {ζ : ℂ} (hζ : ‖ζ‖ = 1) (x : ℝ) :
    cayleyAt ζ (cayleyLow ζ x) - x = 0 := by
  have hζ0 : ζ ≠ 0 := by rintro rfl; simp at hζ
  have hne : (x : ℂ) + I ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this
  rw [cayleyLow, cayleyInv, cayleyAt, zero_add]
  have hden : ζ - ζ * (x - I) / (x + I) = ζ * (2 * I) / (x + I) := by field_simp; ring
  rw [hden, sub_eq_zero]
  field_simp
  ring

/-- The inverse Cayley map tends to `ζ₋` at `0`. -/
theorem tendsto_cayleyInv_zero {ζ : ℂ} {x : ℝ} {v : ℕ → ℂ} (hv : Tendsto v atTop (𝓝 0)) :
    Tendsto (fun j => cayleyInv ζ x (v j)) atTop (𝓝 (cayleyLow ζ x)) := by
  have hne : (0 : ℂ) + x + I ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this
  have hc : ContinuousAt (cayleyInv ζ x) 0 :=
    (continuousAt_const.mul ((continuousAt_id.add continuousAt_const).sub continuousAt_const)).div
      ((continuousAt_id.add continuousAt_const).add continuousAt_const) hne
  exact hc.tendsto.comp hv

end Thurston
