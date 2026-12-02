module

public import Thurston.MS.InjectivityRadius
public import Thurston.MS.CayleyIsometry

@[expose] public section

/-! # High horoballs of a parabolic deck element miss every compact core

Let `π` be a holomorphic disc cover of `X ∖ A` and `G` a deck transformation without fixed points.
Suppose `G` acts in Cayley coordinates `M = cayleyAt ζ - x` as the translation `M ∘ G = M + t`.

**Theorem** (`horoball_avoids_compact`). For every compact `K ⊆ X ∖ A` there is `h₀` such that
no point `w` with `Im M(w) ≥ h₀` lies over `K`.

**Proof.** `G` moves `w` by at most `|t| / (2 Im M(w))` in hyperbolic distance: the Cayley map is
an isometry onto half of Mathlib's distance on `ℍ` (`hyperbolicDist_eq_half_dist_cayleyAt`),
and `dist_ℍ(z, z + t) ≤ |t| / Im z` (Mathlib `UpperHalfPlane.dist_le_dist_coe_div_sqrt`). Over `K`
every non-trivial deck map moves points by at least the injectivity radius `ε`
(`IsHoloDiscCover.exists_injRadius`).

This is the first step of "a parabolic deck element comes from a peripheral loop": high
horocycles project into small punctured neighbourhoods of the marks.
-/

open Set Metric Complex TauCeti

noncomputable section

namespace Thurston.MS.IsHoloDiscCover

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {A : Set X} {π : ℂ → X}

/-- The displacement of a point under a translation of `ℍ`, in the disc. -/
theorem hyperbolicDist_le_of_translation {ζ w : ℂ} {x t : ℝ} {G : ℂ → ℂ} (hζ : ‖ζ‖ = 1)
    (hw : ‖w‖ < 1) (hGw : ‖G w‖ < 1) (hM : cayleyAt ζ (G w) - x = cayleyAt ζ w - x + t) :
    hyperbolicDist w (G w) ≤ |t| / (2 * (cayleyAt ζ w - x).im) := by
  rw [hyperbolicDist_eq_half_dist_cayleyAt hζ hw hGw x]
  have hb := UpperHalfPlane.dist_le_dist_coe_div_sqrt
    (⟨cayleyAt ζ w - x, cayleyAt_sub_im_pos hζ hw x⟩ : UpperHalfPlane)
    ⟨cayleyAt ζ (G w) - x, cayleyAt_sub_im_pos hζ hGw x⟩
  set h := (cayleyAt ζ w - x).im with hh
  have hpos : 0 < h := cayleyAt_sub_im_pos hζ hw x
  have him : (cayleyAt ζ (G w) - x).im = h := by rw [hM, add_im, ofReal_im, add_zero]
  have hd : dist (cayleyAt ζ w - x) (cayleyAt ζ (G w) - x) = |t| := by
    rw [hM, dist_eq_norm]; simp
  have hb' : dist (⟨cayleyAt ζ w - x, cayleyAt_sub_im_pos hζ hw x⟩ : UpperHalfPlane)
      ⟨cayleyAt ζ (G w) - x, cayleyAt_sub_im_pos hζ hGw x⟩ ≤ |t| / h := by
    refine hb.trans (le_of_eq ?_)
    show dist (cayleyAt ζ w - x) (cayleyAt ζ (G w) - x) /
      √((cayleyAt ζ w - x).im * (cayleyAt ζ (G w) - x).im) = _
    rw [hd, him, ← hh, Real.sqrt_mul_self hpos.le]
  calc _ ≤ |t| / h / 2 := by gcongr
    _ = |t| / (2 * h) := by rw [div_div, mul_comm]

/-- **High horoballs miss every compact core.** -/
theorem horoball_avoids_compact (hπ : IsHoloDiscCover A π) {K : Set X} (hK : IsCompact K)
    (hKA : ∀ y ∈ K, y ∉ A) {G : ℂ → ℂ} (hG : IsDiskAutPlus G)
    (hGπ : ∀ z : ℂ, ‖z‖ < 1 → π (G z) = π z) (hfree : ∀ z : ℂ, ‖z‖ < 1 → G z ≠ z)
    {ζ : ℂ} {x t : ℝ} (hζ : ‖ζ‖ = 1)
    (hM : ∀ z : ℂ, ‖z‖ < 1 → cayleyAt ζ (G z) - x = cayleyAt ζ z - x + t) :
    ∃ h₀ : ℝ, ∀ w : ℂ, ‖w‖ < 1 → h₀ ≤ (cayleyAt ζ w - x).im → π w ∉ K := by
  obtain ⟨ε, hε, hinj⟩ := hπ.exists_injRadius hK hKA
  refine ⟨|t| / ε + 1, fun w hw hh hwK => ?_⟩
  have hGw := isDiskAutPlus_mapsTo_disk G hG w hw
  have h1 := hinj w (G w) hw hGw hwK (hGπ w hw) (hfree w hw)
  have h2 := hyperbolicDist_le_of_translation hζ hw hGw (hM w hw)
  have hpos : 0 < (cayleyAt ζ w - x).im := cayleyAt_sub_im_pos hζ hw x
  have h3 : |t| / (2 * (cayleyAt ζ w - x).im) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have : |t| / ε + 1 ≤ (cayleyAt ζ w - x).im := hh
    have h4 : |t| < ε * (cayleyAt ζ w - x).im := by
      have := (div_lt_iff₀ hε).1 (lt_of_lt_of_le (lt_add_one _) this)
      linarith [mul_comm ε (cayleyAt ζ w - x).im]
    nlinarith
  linarith

end Thurston.MS.IsHoloDiscCover
