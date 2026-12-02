module

public import Thurston.Topology.AnnulusPair
public import Thurston.Topology.DeckClassify

@[expose] public section

/-! # Lifted lines and the dilation deck maps (band route A, refined assembly)

Setting: a lift `Γ` of a loop `γ` with dilation deck element `M ∘ G = kM`, in Cayley coordinates
`N = cayleyAt ζ - x`, and `ℓ = |log k|`.

* `exists_eq_of_hqMap_eq_lift`: if `hqMap ℓ v = hqMap ℓ (N(Γ s))` for `v ∈ ℍ`, then
  `v = N(Γ(s + j))` for an integer `j`. So the `hqMap`-preimage of the annulus loop is the lifted
  line `N Γ(ℝ)`.
* `dilDeck j = N⁻¹ ∘ (k^j ·) ∘ N`. These maps send the disc to itself, are continuous there, and
  commute with `π` (`pi_dilDeck`).
* `eqOn_dilDeck_of_mem_line`: a deck map `h` sending one point `Γ s` of the lifted line to another
  point `Γ s'` of it is a dilation deck map on the disc, provided `γ` is simple.
-/

open Set Metric Complex Topology Filter

noncomputable section

namespace Thurston.MS.IsHoloDiscCover

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {A : Set X} {π : ℂ → X}

/-- **The `hqMap`-preimage of the annulus loop is the lifted line.** -/
theorem exists_eq_of_hqMap_eq_lift {Γ : C(ℝ, ball (0 : ℂ) 1)} {G : ℂ → ℂ}
    (hGΓ : ∀ s, (Γ (s + 1) : ℂ) = G (Γ s)) {ζ : ℂ} {x k : ℝ} (hζ : ‖ζ‖ = 1) (hk : 0 < k)
    (hk1 : k ≠ 1) (hkM : ∀ z : ℂ, ‖z‖ < 1 → cayleyAt ζ (G z) - x = k * (cayleyAt ζ z - x))
    {v : ℂ} (hv : 0 < v.im) {s : ℝ}
    (h : hqMap |Real.log k| v = hqMap |Real.log k| (cayleyAt ζ (Γ s) - x)) :
    ∃ j : ℤ, v = cayleyAt ζ (Γ (s + j)) - x := by
  have hℓpos : 0 < |Real.log k| := abs_pos.2 (Real.log_ne_zero_of_pos_of_ne_one hk hk1)
  obtain ⟨σ, hσ, hkσ⟩ := exists_sign_exp hk hk1
  have hd : ‖(Γ s : ℂ)‖ < 1 := mem_ball_zero_iff.1 (Γ s).2
  obtain ⟨m, hm⟩ := hqMap_eq_iff hℓpos (ne_zero_of_mem_upperHalf' hv)
    (ne_zero_of_mem_upperHalf' (cayleyAt_sub_im_pos hζ hd x)) h
  have hexp : exp (m * |Real.log k|) = (k : ℂ) ^ (σ * m) := by
    rw [hkσ, ← exp_int_mul]
    congr 1
    rcases hσ with rfl | rfl <;> push_cast <;> ring
  rw [hexp, ← cayleyAt_shift_int hGΓ hk hkM] at hm
  exact ⟨σ * m, hm⟩

/-- The dilation deck maps `N⁻¹ ∘ (k^j ·) ∘ N`. -/
def dilDeck (ζ : ℂ) (x k : ℝ) (j : ℤ) (z : ℂ) : ℂ :=
  cayleyInv ζ x ((k : ℂ) ^ j * (cayleyAt ζ z - x))

theorem dilDeck_im_pos {ζ : ℂ} {x k : ℝ} (hζ : ‖ζ‖ = 1) (hk : 0 < k) (j : ℤ) {z : ℂ}
    (hz : ‖z‖ < 1) : 0 < ((k : ℂ) ^ j * (cayleyAt ζ z - x)).im := by
  have : ((k : ℂ) ^ j) = ((k ^ j : ℝ) : ℂ) := by push_cast; rfl
  rw [this, im_ofReal_mul]
  exact mul_pos (zpow_pos hk j) (cayleyAt_sub_im_pos hζ hz x)

theorem norm_dilDeck_lt {ζ : ℂ} {x k : ℝ} (hζ : ‖ζ‖ = 1) (hk : 0 < k) (j : ℤ) {z : ℂ}
    (hz : ‖z‖ < 1) : ‖dilDeck ζ x k j z‖ < 1 :=
  norm_cayleyInv_lt hζ (dilDeck_im_pos hζ hk j hz)

theorem continuousOn_dilDeck {ζ : ℂ} {x k : ℝ} (hζ : ‖ζ‖ = 1) (hk : 0 < k) (j : ℤ) :
    ContinuousOn (dilDeck ζ x k j) (ball 0 1) := by
  intro z hz
  have hz' := mem_ball_zero_iff.1 hz
  have hc : ContinuousAt (fun z => (k : ℂ) ^ j * (cayleyAt ζ z - x)) z :=
    continuousAt_const.mul ((cayleyAt_differentiableAt
      (sub_ne_zero_of_norm hζ hz')).continuousAt.sub continuousAt_const)
  exact (ContinuousAt.comp (g := cayleyInv ζ x) (f := fun z => (k : ℂ) ^ j * (cayleyAt ζ z - x))
    ((continuousOn_cayleyInv (x := x) (ζ := ζ)).continuousAt
      (isOpen_lt continuous_const continuous_im |>.mem_nhds (dilDeck_im_pos hζ hk j hz')))
    hc).continuousWithinAt

/-- **The dilation deck maps commute with `π`.** -/
theorem pi_dilDeck {G : ℂ → ℂ} (hGd : ∀ z : ℂ, ‖z‖ < 1 → ‖G z‖ < 1)
    (hGπ : ∀ z : ℂ, ‖z‖ < 1 → π (G z) = π z) {ζ : ℂ} {x k : ℝ} (hζ : ‖ζ‖ = 1) (hk : 0 < k)
    (hkM : ∀ z : ℂ, ‖z‖ < 1 → cayleyAt ζ (G z) - x = k * (cayleyAt ζ z - x)) (j : ℤ)
    {z : ℂ} (hz : ‖z‖ < 1) : π (dilDeck ζ x k j z) = π z := by
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  -- one step: `π (N⁻¹ (k v)) = π (N⁻¹ v)` on `ℍ`
  have hstep : ∀ v : ℂ, 0 < v.im → π (cayleyInv ζ x (k * v)) = π (cayleyInv ζ x v) := by
    intro v hv
    have hw := norm_cayleyInv_lt (x := x) hζ hv
    have : cayleyInv ζ x (k * v) = G (cayleyInv ζ x v) := by
      rw [← cayleyAt_cayleyInv (x := x) hζ hv, ← hkM _ hw, cayleyInv_cayleyAt hζ (hGd _ hw),
        cayleyAt_cayleyInv hζ hv]
    rw [this, hGπ _ hw]
  have hpos : ∀ (n : ℕ) (v : ℂ), 0 < v.im → π (cayleyInv ζ x ((k : ℂ) ^ n * v)) =
      π (cayleyInv ζ x v) := by
    intro n
    induction n with
    | zero => intro v _; simp
    | succ n ih =>
      intro v hv
      have hv' : 0 < ((k : ℂ) ^ n * v).im := by
        have : ((k : ℂ) ^ n) = ((k ^ n : ℝ) : ℂ) := by push_cast; rfl
        rw [this, im_ofReal_mul]; exact mul_pos (pow_pos hk n) hv
      rw [pow_succ, mul_comm ((k : ℂ) ^ n) k, mul_assoc, hstep _ hv', ih v hv]
  have hv := cayleyAt_sub_im_pos hζ hz x
  have hbase : π (cayleyInv ζ x (cayleyAt ζ z - x)) = π z := by rw [cayleyInv_cayleyAt hζ hz]
  rw [dilDeck]
  rcases j.eq_nat_or_neg with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast, hpos n _ hv, hbase]
  · have hv' : 0 < ((k : ℂ) ^ (-(n : ℤ)) * (cayleyAt ζ z - x)).im := dilDeck_im_pos hζ hk _ hz
    have := hpos n _ hv'
    rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ hk0] at this
    simp only [add_neg_cancel, zpow_zero, one_mul] at this
    rw [← this, hbase]

/-- **A deck map moving a point of the lifted line along the line is a dilation deck map.** -/
theorem eqOn_dilDeck_of_mem_line (hπ : IsHoloDiscCover A π) (γ : C(Circle, (Aᶜ : Set X)))
    (hs : IsSimpleLoop γ) {Γ : C(ℝ, ball (0 : ℂ) 1)}
    (hΓ : ∀ s, π (Γ s) = γ (Circle.exp (2 * Real.pi * s))) {G : ℂ → ℂ}
    (hGd : ∀ z : ℂ, ‖z‖ < 1 → ‖G z‖ < 1) (hGπ : ∀ z : ℂ, ‖z‖ < 1 → π (G z) = π z)
    (hGΓ : ∀ s, (Γ (s + 1) : ℂ) = G (Γ s)) {ζ : ℂ} {x k : ℝ} (hζ : ‖ζ‖ = 1) (hk : 0 < k)
    (hkM : ∀ z : ℂ, ‖z‖ < 1 → cayleyAt ζ (G z) - x = k * (cayleyAt ζ z - x))
    {h : ℂ → ℂ} (hh : IsDiskAutPlus h) (hhπ : ∀ z : ℂ, ‖z‖ < 1 → π (h z) = π z) {s s' : ℝ}
    (hss : h (Γ s) = Γ s') : ∃ j : ℤ, EqOn h (dilDeck ζ x k j) (ball 0 1) := by
  have hd : ∀ s, ‖(Γ s : ℂ)‖ < 1 := fun s => mem_ball_zero_iff.1 (Γ s).2
  -- `s' = s + m`
  have hγ : γ (Circle.exp (2 * Real.pi * s')) = γ (Circle.exp (2 * Real.pi * s)) := by
    apply Subtype.ext
    rw [← hΓ, ← hΓ, ← hss, hhπ _ (hd s)]
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hs hγ)
  have hs' : s' = s + m := by
    have := hm
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    field_simp at this
    linarith
  refine ⟨m, ?_⟩
  have hpt : h (Γ s) = dilDeck ζ x k m (Γ s) := by
    rw [hss, hs', dilDeck, ← cayleyAt_shift_int hGΓ hk hkM s m, cayleyInv_cayleyAt hζ (hd _)]
  exact hπ.eqOn_of_lift isOpen_ball (convex_ball 0 1)
    (fun z hz => (IsDiskAutPlus.continuousAt hh (mem_ball_zero_iff.1 hz).le).continuousWithinAt)
    (continuousOn_dilDeck hζ hk m)
    (fun z hz => isDiskAutPlus_mapsTo_disk h hh z (mem_ball_zero_iff.1 hz))
    (fun z hz => norm_dilDeck_lt hζ hk m (mem_ball_zero_iff.1 hz))
    (fun z hz => by
      rw [hhπ z (mem_ball_zero_iff.1 hz), pi_dilDeck hGd hGπ hζ hk hkM m (mem_ball_zero_iff.1 hz)])
    (mem_ball_zero_iff.2 (hd s)) hpt

end Thurston.MS.IsHoloDiscCover
