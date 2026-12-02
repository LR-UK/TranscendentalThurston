module

public import Thurston.Topology.StripLift
public import Thurston.Topology.DeckClassify
public import Thurston.Topology.AnnulusWinding

@[expose] public section

/-! # A deck map sending the lifted line into a sector is a dilation

Setting: a lift `Γ` with dilation deck element `M ∘ G = kM` (`k > 0`, `k ≠ 1`) in Cayley
coordinates `N = cayleyAt ζ - x`.

**Theorem** (`dilation_of_line_in_sector`). Let `h` be a fixed-point-free disc automorphism such
that `arg N(h(Γ s)) ∈ [θ₁, θ₂] ⊂ (0, π)` for all `s`. Then `N ∘ h = c N` on the disc, for some
`c > 0`.

**Proof.** Along the line, `N(Γ n) = k^n N(Γ 0)`. One of `n ↦ Γ(n)`, `n ↦ Γ(-n)` runs to `ζ` (its
`N`-values tend to `∞`) and the other to `ζ₋` (its `N`-values tend to `0`). The endpoint lemma
puts `h ζ` and `h ζ₋` in `{ζ, ζ₋}`. Injectivity of `h` on the circle excludes equal values. The
swap is impossible (`false_of_swaps_endpoints`), and fixing both gives a dilation
(`dilation_of_fixes_endpoints`).
-/

open Set Metric Complex Topology Filter

noncomputable section

namespace Thurston.MS.IsHoloDiscCover

/-- A disc automorphism is injective on the closed disc. -/
theorem IsDiskAutPlus.injOn_closedBall {g : ℂ → ℂ} (hg : IsDiskAutPlus g) {z w : ℂ}
    (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (h : g z = g w) : z = w := by
  obtain ⟨g', -, hg'l, -⟩ := isDiskAutPlus_inv g hg
  rw [← hg'l z hz, ← hg'l w hw, h]

/-- The two ends of the lifted line. -/
theorem exists_line_ends {Γ : C(ℝ, ball (0 : ℂ) 1)} {G : ℂ → ℂ}
    (hGΓ : ∀ s, (Γ (s + 1) : ℂ) = G (Γ s)) {ζ : ℂ} {x k : ℝ} (hζ : ‖ζ‖ = 1) (hk : 0 < k)
    (hk1 : k ≠ 1) (hkM : ∀ z : ℂ, ‖z‖ < 1 → cayleyAt ζ (G z) - x = k * (cayleyAt ζ z - x)) :
    ∃ t₁ t₂ : ℕ → ℝ,
      Tendsto (fun n => ‖cayleyAt ζ (Γ (t₁ n)) - x‖) atTop atTop ∧
      Tendsto (fun n => cayleyAt ζ (Γ (t₂ n)) - x) atTop (𝓝 0) := by
  have hd : ‖(Γ 0 : ℂ)‖ < 1 := mem_ball_zero_iff.1 (Γ 0).2
  set v₀ := cayleyAt ζ (Γ 0) - x with hv₀
  have hv₀pos : 0 < ‖v₀‖ := norm_pos_iff.2 (ne_zero_of_mem_upperHalf'
    (cayleyAt_sub_im_pos hζ hd x))
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hpos : ∀ n : ℕ, cayleyAt ζ (Γ n) - x = (k : ℂ) ^ n * v₀ := fun n => by
    have := cayleyAt_shift_int hGΓ hk hkM 0 n
    simpa using this
  have hneg : ∀ n : ℕ, cayleyAt ζ (Γ (-(n : ℝ))) - x = ((k : ℂ)⁻¹) ^ n * v₀ := fun n => by
    have := cayleyAt_shift_int hGΓ hk hkM 0 (-(n : ℤ))
    simp only [zero_add, Int.cast_neg, Int.cast_natCast] at this
    rw [this, zpow_neg, zpow_natCast, inv_pow]
  have hnorm : ∀ (c : ℝ) (n : ℕ), 0 < c → ‖((c : ℂ)) ^ n * v₀‖ = c ^ n * ‖v₀‖ := fun c n hc => by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hc.le]
  rcases lt_or_gt_of_ne hk1 with hlt | hgt
  · -- `k < 1`: backwards to `∞`, forwards to `0`
    refine ⟨fun n => -(n : ℝ), fun n => (n : ℝ), ?_, ?_⟩
    · have hki : 1 < k⁻¹ := one_lt_inv₀ hk |>.2 hlt
      simp only [hneg]
      have : ∀ n : ℕ, ‖((k : ℂ)⁻¹) ^ n * v₀‖ = (k⁻¹) ^ n * ‖v₀‖ := fun n => by
        rw [← ofReal_inv]; exact hnorm _ n (inv_pos.2 hk)
      simp only [this]
      exact (tendsto_pow_atTop_atTop_of_one_lt hki).atTop_mul_const hv₀pos
    · simp only [hpos]
      have : Tendsto (fun n : ℕ => (k : ℂ) ^ n) atTop (𝓝 0) := by
        apply tendsto_pow_atTop_nhds_zero_of_norm_lt_one
        rw [Complex.norm_real, Real.norm_of_nonneg hk.le]; exact hlt
      simpa using this.mul_const v₀
  · -- `k > 1`: forwards to `∞`, backwards to `0`
    refine ⟨fun n => (n : ℝ), fun n => -(n : ℝ), ?_, ?_⟩
    · simp only [hpos]
      have : ∀ n : ℕ, ‖((k : ℂ)) ^ n * v₀‖ = k ^ n * ‖v₀‖ := fun n => hnorm _ n hk
      simp only [this]
      exact (tendsto_pow_atTop_atTop_of_one_lt hgt).atTop_mul_const hv₀pos
    · simp only [hneg]
      have : Tendsto (fun n : ℕ => ((k : ℂ)⁻¹) ^ n) atTop (𝓝 0) := by
        apply tendsto_pow_atTop_nhds_zero_of_norm_lt_one
        rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hk.le]
        exact inv_lt_one_of_one_lt₀ hgt
      simpa using this.mul_const v₀

/-- **A deck map sending the lifted line into a sector is a dilation.** -/
theorem dilation_of_line_in_sector {Γ : C(ℝ, ball (0 : ℂ) 1)} {G : ℂ → ℂ}
    (hGΓ : ∀ s, (Γ (s + 1) : ℂ) = G (Γ s)) {ζ : ℂ} {x k : ℝ} (hζ : ‖ζ‖ = 1) (hk : 0 < k)
    (hk1 : k ≠ 1) (hkM : ∀ z : ℂ, ‖z‖ < 1 → cayleyAt ζ (G z) - x = k * (cayleyAt ζ z - x))
    {h : ℂ → ℂ} (hh : IsDiskAutPlus h) (hfree : ∀ z : ℂ, ‖z‖ < 1 → h z ≠ z) {θ₁ θ₂ : ℝ}
    (hθ₁ : 0 < θ₁) (hθ₂ : θ₂ < Real.pi)
    (hsec : ∀ s, arg (cayleyAt ζ (h (Γ s)) - x) ∈ Icc θ₁ θ₂) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : ℂ, ‖z‖ < 1 → cayleyAt ζ (h z) - x = c * (cayleyAt ζ z - x) := by
  have hd : ∀ s, ‖(Γ s : ℂ)‖ < 1 := fun s => mem_ball_zero_iff.1 (Γ s).2
  obtain ⟨t₁, t₂, ht₁, ht₂⟩ := exists_line_ends hGΓ hζ hk hk1 hkM
  have hround : ∀ s, cayleyInv ζ x (cayleyAt ζ (Γ s) - x) = Γ s :=
    fun s => cayleyInv_cayleyAt hζ (hd s)
  have hsec' : ∀ t : ℕ → ℝ, ∀ n, arg (cayleyAt ζ (h (cayleyInv ζ x
      (cayleyAt ζ (Γ (t n)) - x))) - x) ∈ Icc θ₁ θ₂ := fun t n => by
    rw [hround]; exact hsec _
  have him : ∀ t : ℕ → ℝ, ∀ n, 0 < (cayleyAt ζ (Γ (t n)) - x).im :=
    fun t n => cayleyAt_sub_im_pos hζ (hd _) x
  have e1 := deck_endpoint_of_tendsto hζ hζ hh (him t₁)
    (tendsto_cayleyInv_of_norm_tendsto hζ ht₁) hθ₁ hθ₂ (hsec' t₁)
  have e2 := deck_endpoint_of_tendsto hζ (norm_cayleyLow hζ x) hh (him t₂)
    (tendsto_cayleyInv_zero ht₂) hθ₁ hθ₂ (hsec' t₂)
  have hlow := norm_cayleyLow hζ x
  have hne := cayleyLow_ne hζ x
  -- turn `N(h ξ) = 0` into `h ξ = ζ₋`
  have tolow : ∀ ξ, ‖ξ‖ = 1 → h ξ ≠ ζ → cayleyAt ζ (h ξ) - x = 0 → h ξ = cayleyLow ζ x :=
    fun ξ hξ hne' h0 => eq_cayleyLow_of_cayleyAt_eq hζ (sub_ne_zero.2 (Ne.symm hne')) h0
  have hinj : ∀ {z w : ℂ}, ‖z‖ ≤ 1 → ‖w‖ ≤ 1 → h z = h w → z = w :=
    fun hz hw e => IsDiskAutPlus.injOn_closedBall hh hz hw e
  rcases e1 with h1 | h1 <;> rcases e2 with h2 | h2
  · exact absurd (hinj hζ.le hlow.le (h1.trans h2.symm)) hne.symm
  · by_cases hζζ : h (cayleyLow ζ x) = ζ
    · exact absurd (hinj hζ.le hlow.le (h1.trans hζζ.symm)) hne.symm
    · exact dilation_of_fixes_endpoints hζ hh h1 (tolow _ hlow hζζ h2)
  · by_cases hζζ : h ζ = ζ
    · exact absurd (hinj hζ.le hlow.le (hζζ.trans h2.symm)) hne.symm
    · exact (false_of_swaps_endpoints hζ hh hfree (tolow _ hζ hζζ h1) h2).elim
  · by_cases hζζ : h ζ = ζ
    · by_cases hζl : h (cayleyLow ζ x) = ζ
      · exact absurd (hinj hζ.le hlow.le (hζζ.trans hζl.symm)) hne.symm
      · exact dilation_of_fixes_endpoints hζ hh hζζ (tolow _ hlow hζl h2)
    · by_cases hζl : h (cayleyLow ζ x) = ζ
      · exact (false_of_swaps_endpoints hζ hh hfree (tolow _ hζ hζζ h1) hζl).elim
      · have a := tolow _ hζ hζζ h1
        have b := tolow _ hlow hζl h2
        exact absurd (hinj hζ.le hlow.le (a.trans b.symm)) hne.symm

/-- `hqMap` turns a real dilation into a rotation. -/
theorem hqMap_ofReal_mul {ℓ c : ℝ} (hc : 0 < c) {v : ℂ} (hv : v ≠ 0) :
    hqMap ℓ (c * v) = exp (2 * Real.pi * I * Real.log c / ℓ) * hqMap ℓ v := by
  rw [hqMap, hqMap, log_ofReal_mul hc hv, ← exp_add]
  congr 1
  ring

theorem norm_exp_two_pi_I_mul_div {a ℓ : ℝ} : ‖exp (2 * Real.pi * I * a / ℓ)‖ = 1 := by
  rw [norm_exp]
  have : (2 * Real.pi * I * a / ℓ : ℂ).re = 0 := by
    have e : (2 * Real.pi * I * a / ℓ : ℂ) = ((2 * Real.pi * a / ℓ : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [e, re_ofReal_mul, I_re, mul_zero]
  rw [this, Real.exp_zero]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {A : Set X} {π : ℂ → X}

/-- **A dilation deck map other than the powers of `G` is impossible.** It would rotate the
annulus loop off itself. -/
theorem false_of_dilation_not_dilDeck (hπ : IsHoloDiscCover A π) (γ : C(Circle, (Aᶜ : Set X)))
    (hs : IsSimpleLoop γ) {Γ : C(ℝ, ball (0 : ℂ) 1)}
    (hΓ : ∀ s, π (Γ s) = γ (Circle.exp (2 * Real.pi * s))) {G : ℂ → ℂ}
    (hGd : ∀ z : ℂ, ‖z‖ < 1 → ‖G z‖ < 1) (hGπ : ∀ z : ℂ, ‖z‖ < 1 → π (G z) = π z)
    (hGΓ : ∀ s, (Γ (s + 1) : ℂ) = G (Γ s)) {ζ : ℂ} {x k : ℝ} (hζ : ‖ζ‖ = 1) (hk : 0 < k)
    (hk1 : k ≠ 1) (hkM : ∀ z : ℂ, ‖z‖ < 1 → cayleyAt ζ (G z) - x = k * (cayleyAt ζ z - x))
    {h : ℂ → ℂ} (hh : IsDiskAutPlus h) (hhπ : ∀ z : ℂ, ‖z‖ < 1 → π (h z) = π z) {c : ℝ}
    (hc : 0 < c) (hhc : ∀ z : ℂ, ‖z‖ < 1 → cayleyAt ζ (h z) - x = c * (cayleyAt ζ z - x))
    (hnot : ∀ j : ℤ, ¬ EqOn h (dilDeck ζ x k j) (ball 0 1)) : False := by
  have hd : ∀ s, ‖(Γ s : ℂ)‖ < 1 := fun s => mem_ball_zero_iff.1 (Γ s).2
  obtain ⟨α, hα, -, -⟩ := exists_annulus_loop_of_dilation γ Γ hΓ hGΓ hζ hk hk1 hkM
  set u : ℂ := exp (2 * Real.pi * I * Real.log c / |Real.log k|) with hu
  have hcover : ∀ θ : Circle, ∃ s : ℝ, Circle.exp (2 * Real.pi * s) = θ := fun θ =>
    ⟨Complex.arg θ / (2 * Real.pi), by
      rw [mul_div_cancel₀ _ (by positivity)]; exact Circle.exp_arg θ⟩
  have hdisj : Disjoint (range α) ((fun w => u * w) '' range α) := by
    rw [disjoint_left]
    rintro _ ⟨θ', rfl⟩ ⟨_, ⟨θ, rfl⟩, heq⟩
    obtain ⟨s, rfl⟩ := hcover θ
    obtain ⟨s', rfl⟩ := hcover θ'
    simp only at heq
    rw [hα, hα, hu, ← hqMap_ofReal_mul hc (ne_zero_of_mem_upperHalf'
      (cayleyAt_sub_im_pos hζ (hd s) x))] at heq
    -- `c N(Γ s)` lies on the lifted line
    have hvim : 0 < ((c : ℂ) * (cayleyAt ζ (Γ s) - x)).im := by
      rw [im_ofReal_mul]; exact mul_pos hc (cayleyAt_sub_im_pos hζ (hd s) x)
    obtain ⟨j, hj⟩ := exists_eq_of_hqMap_eq_lift hGΓ hζ hk hk1 hkM hvim heq
    rw [← hhc _ (hd s), sub_left_inj] at hj
    have hpt : h (Γ s) = Γ (s' + j) :=
      cayleyAt_injOn hζ (mem_ball_zero_iff.2 (isDiskAutPlus_mapsTo_disk h hh _ (hd s)))
        (mem_ball_zero_iff.2 (hd _)) hj
    obtain ⟨m, hm⟩ := eqOn_dilDeck_of_mem_line hπ γ hs hΓ hGd hGπ hGΓ hζ hk hkM hh hhπ hpt
    exact hnot m hm
  exact false_of_rotation_disjoint (isJordanCurve_range α.continuous (by
    obtain ⟨α', hα', -, hinj⟩ := exists_annulus_loop_of_dilation γ Γ hΓ hGΓ hζ hk hk1 hkM
    have : α = α' := by
      ext θ
      obtain ⟨s, rfl⟩ := hcover θ
      rw [hα, hα']
    exact this ▸ hinj hs))
    (zero_mem_filledHull_annulus_loop Γ hGΓ hζ hk hk1 hkM α hα) norm_exp_two_pi_I_mul_div hdisj

theorem dilDeck_zero {ζ : ℂ} {x k : ℝ} (hζ : ‖ζ‖ = 1) {z : ℂ} (hz : ‖z‖ < 1) :
    dilDeck ζ x k 0 z = z := by
  rw [dilDeck, zpow_zero, one_mul, cayleyInv_cayleyAt hζ hz]

/-- The `hqMap` value is unchanged by a dilation deck map. -/
theorem hqMap_dilDeck {ζ : ℂ} {x k : ℝ} (hζ : ‖ζ‖ = 1) (hk : 0 < k) (hk1 : k ≠ 1) (j : ℤ)
    {v : ℂ} (hv : 0 < v.im) :
    hqMap |Real.log k| (cayleyAt ζ (dilDeck ζ x k j (cayleyInv ζ x v)) - x) =
      hqMap |Real.log k| v := by
  have hℓpos : 0 < |Real.log k| := abs_pos.2 (Real.log_ne_zero_of_pos_of_ne_one hk hk1)
  obtain ⟨σ, hσ, hkσ⟩ := exists_sign_exp hk hk1
  have hz := norm_cayleyInv_lt (x := x) hζ hv
  rw [dilDeck, cayleyAt_cayleyInv hζ (dilDeck_im_pos hζ hk j hz), cayleyAt_cayleyInv hζ hv]
  have : (k : ℂ) ^ j = exp (((σ * j : ℤ) : ℂ) * |Real.log k|) := by
    rw [hkσ, ← exp_int_mul]
    congr 1
    rcases hσ with rfl | rfl <;> push_cast <;> ring
  rw [this, hqMap_dilate hℓpos _ (ne_zero_of_mem_upperHalf' hv)]

end Thurston.MS.IsHoloDiscCover
