module

public import Thurston.MS.HoloDiscCover
public import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Density

@[expose] public section

/-! # Injectivity radius of the disc cover over a compact core

Let `π` be a holomorphic disc cover of `X ∖ A` and `K ⊆ X ∖ A` compact.

**Theorem** (`IsHoloDiscCover.exists_injRadius`). There is `ε > 0` such that two distinct points of
the disc in one fibre over `K` are at hyperbolic distance at least `ε`. Equivalently, every deck
transformation other than the identity moves every point over `K` by at least `ε`: the systole of
`X ∖ A` restricted to `K` is positive.

**Proof.** Locally near `y ∈ K`, take a local section `s` of `π` with `s ∘ π = id` on a Euclidean
ball `B(w*, r)` around `w* = s(y)`. For `w` over a point near `y`, a deck transformation `H` moves
`w` to `v = s(π w) ∈ B(w*, r/2)`. Deck maps are hyperbolic isometries, and the Euclidean distance
is at most twice the hyperbolic one (`norm_sub_le_two_mul_hyperbolicDist`). So a fibre point `z`
with `d(w, z) < r/4` has `H z ∈ B(w*, r)`, whence `H z = s(π(H z)) = s(π w) = H w` and `z = w`. A
compactness induction over `K` gives a uniform `ε`.

Tau Ceti has the cofinite-Fuchsian version (`IsCofinite.exists_pos_le_dist_smul_of_two_lt_abs_trace`)
in `PSL(2, ℝ)` form. The direct argument avoids bridging our deck group to that setting.
-/

open Set Metric Filter Topology Complex TauCeti

noncomputable section

namespace Thurston.MS

/-- Euclidean distance is at most twice the hyperbolic distance in the disc. -/
theorem norm_sub_le_two_mul_hyperbolicDist {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    ‖z - w‖ ≤ 2 * hyperbolicDist z w := by
  have hp := (pseudoHyperbolicExpr_mem_Ioo_of_norm_lt_one hz hw).2
  have h := norm_sub_div_norm_one_sub_conj_mul_le_hyperbolicDist hp
  have hden : ‖1 - (starRingEnd ℂ) w * z‖ ≤ 2 := by
    calc ‖1 - (starRingEnd ℂ) w * z‖ ≤ ‖(1 : ℂ)‖ + ‖(starRingEnd ℂ) w * z‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by
          rw [norm_one, norm_mul, Complex.norm_conj]
          gcongr
          nlinarith [norm_nonneg w, norm_nonneg z]
      _ = 2 := by norm_num
  have hpos : 0 < ‖1 - (starRingEnd ℂ) w * z‖ := by
    have : ‖(starRingEnd ℂ) w * z‖ < 1 := by
      rw [norm_mul, Complex.norm_conj]; nlinarith [norm_nonneg w, norm_nonneg z]
    have := norm_sub_norm_le (1 : ℂ) ((starRingEnd ℂ) w * z)
    rw [norm_one] at this; linarith
  have hd : 0 ≤ hyperbolicDist z w := le_trans (div_nonneg (norm_nonneg _) hpos.le) h
  rw [div_le_iff₀ hpos] at h
  nlinarith

namespace IsHoloDiscCover

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {A : Set X} {π : ℂ → X}

/-- **Injectivity radius over a compact core.** -/
theorem exists_injRadius (hπ : IsHoloDiscCover A π) {K : Set X} (hK : IsCompact K)
    (hKA : ∀ y ∈ K, y ∉ A) :
    ∃ ε > 0, ∀ w z : ℂ, ‖w‖ < 1 → ‖z‖ < 1 → π w ∈ K → π z = π w → z ≠ w →
      ε ≤ hyperbolicDist w z := by
  let P : Set X → Prop := fun S => ∃ ε > 0, ∀ w z : ℂ, ‖w‖ < 1 → ‖z‖ < 1 → π w ∈ S →
    π z = π w → z ≠ w → ε ≤ hyperbolicDist w z
  refine hK.induction_on (p := P) ⟨1, one_pos, fun _ _ _ _ h => h.elim⟩
    (fun S T hST ⟨ε, hε, h⟩ => ⟨ε, hε, fun w z hw hz hwS => h w z hw hz (hST hwS)⟩)
    (fun S T ⟨ε₁, h₁, H₁⟩ ⟨ε₂, h₂, H₂⟩ => ⟨min ε₁ ε₂, lt_min h₁ h₂, fun w z hw hz hwST hzw hne =>
      hwST.elim (fun h => (min_le_left _ _).trans (H₁ w z hw hz h hzw hne))
        (fun h => (min_le_right _ _).trans (H₂ w z hw hz h hzw hne))⟩) ?_
  intro y hy
  obtain ⟨ws, hws, hwsy⟩ := hπ.surj y (hKA y hy)
  obtain ⟨s, hsd, hsev, hsleft⟩ := hπ.localInv ws hws
  rw [hwsy] at hsd hsev
  obtain ⟨r, hr, hrleft⟩ := Metric.eventually_nhds_iff.1 hsleft
  have hsws : s y = ws := by rw [← hwsy]; exact hsleft.self_of_nhds
  have hsc : ContinuousAt s y := hsd.continuousAt
  have hN : {y' | (‖s y'‖ < 1 ∧ π (s y') = y') ∧ s y' ∈ ball ws (r / 2)} ∈ 𝓝 y :=
    hsev.and (hsc.preimage_mem_nhds (hsws ▸ ball_mem_nhds _ (half_pos hr)))
  refine ⟨_, mem_nhdsWithin_of_mem_nhds hN, r / 4, by positivity,
    fun w z hw hz ⟨⟨hv1, hvπ⟩, hvb⟩ hzw hne => ?_⟩
  by_contra hlt
  push_neg at hlt
  set v := s (π w) with hv
  obtain ⟨H, hH, hHw, hHπ⟩ := hπ.exists_deck hw hv1 hvπ.symm
  have hHz : ‖H z‖ < 1 := isDiskAutPlus_mapsTo_disk H hH z hz
  have hd : hyperbolicDist v (H z) < r / 4 := by
    rw [← hHw, hyperbolicDist_diskAutPlus hH hw hz]; exact hlt
  have hE : ‖v - H z‖ < r / 2 := by
    have := norm_sub_le_two_mul_hyperbolicDist hv1 hHz
    linarith
  have hball : H z ∈ ball ws r := by
    rw [mem_ball, dist_eq_norm]
    have : ‖v - ws‖ < r / 2 := by rw [← dist_eq_norm]; exact hvb
    calc ‖H z - ws‖ = ‖(H z - v) + (v - ws)‖ := by ring_nf
      _ ≤ ‖H z - v‖ + ‖v - ws‖ := norm_add_le _ _
      _ < r / 2 + r / 2 := by rw [norm_sub_rev] at hE; exact add_lt_add hE this
      _ = r := by ring
  have hHzv : H z = v := by
    have h1 := hrleft (mem_ball.1 hball)
    rw [hHπ z hz, hzw] at h1
    exact h1.symm
  -- `H` is injective on the disc
  obtain ⟨H', -, hH'l, -⟩ := isDiskAutPlus_inv H hH
  apply hne
  have := congrArg H' (hHzv.trans hHw.symm)
  rwa [hH'l z hz.le, hH'l w hw.le] at this

end IsHoloDiscCover

end Thurston.MS
