module

public import Thurston.Topology.BandAnnulus
public import Thurston.Topology.AnnulusCircles
public import LiZhongQC.Lemmas.Conformal

@[expose] public section

/-! # The core of the round model of a band surrounds the hole (band route A, M1)

Let `Ω = ringRegion O I` be a ring region between Jordan curves, with `I` inside `O` and `0` in the
filled hull of `I`. Let `ψ` map the round annulus `r₁ < |z| < r₂` conformally onto `Ω`.

**Theorem** (`round_model_circle_around_zero`). For `r₁ < ρ < r₂`, the image `C = ψ(|z| = ρ)` is a
Jordan curve with `0` in its filled hull.

**Proof.** Suppose `0 ∉ filledHull C`.
1. `filledHull I` and `O` are connected and miss `C`. Neither can lie inside `C`: that would put `0`
   in `filledHull C`, or `filledHull I ⊆ filledHull O ⊆ filledHull C`. So both lie outside, and
   `filledHull C ⊆ Ω`.
2. One half of the round annulus is mapped inside `C` (`annulus_halves_opposite_sides`), hence into
   the compact set `filledHull C`. Its preimage under `ψ⁻¹` is then compact in the open annulus.
   But it contains a half-annulus reaching the boundary circle, a contradiction.
-/

open Set Metric Topology TauCeti LiZhongQC

noncomputable section

namespace Thurston

/-- **The core of the round model of a band surrounds the hole.** -/
theorem round_model_circle_around_zero {O I : Set ℂ} (hO : IsJordanCurve O) (hI : IsJordanCurve I)
    (hin : I ⊆ filledHull O \ O) (h0 : (0 : ℂ) ∈ filledHull I) {ψ : ℂ → ℂ} {r₁ r₂ ρ : ℝ}
    (hr₁ : 0 < r₁) (hψ : IsConformalOnto ψ (annulus r₁ r₂) (ringRegion O I))
    (hρ : r₁ < ρ ∧ ρ < r₂) :
    IsJordanCurve (ψ '' sphere 0 ρ) ∧ (0 : ℂ) ∈ filledHull (ψ '' sphere 0 ρ) := by
  have hρ0 : 0 < ρ := hr₁.trans hρ.1
  have hAo : IsOpen (annulus r₁ r₂) := isOpen_annulus r₁ r₂
  have hψc : ContinuousOn ψ (annulus r₁ r₂) := hψ.1.continuousOn
  have hsph : sphere (0 : ℂ) ρ ⊆ annulus r₁ r₂ := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz; exact ⟨hz ▸ hρ.1, hz ▸ hρ.2⟩
  -- the circle image is a Jordan curve
  obtain ⟨α, hαr, hα⟩ := exists_circle_loop hρ0 (hψc.mono hsph)
  have hαinj : Function.Injective α := fun θ θ' h => by
    rw [hα, hα] at h
    have hm : ∀ θ : Circle, (ρ : ℂ) * θ ∈ annulus r₁ r₂ := fun θ => hsph (by
      rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le,
        Circle.norm_coe, mul_one])
    have := hψ.2.1 (hm θ) (hm θ') h
    exact Subtype.ext (mul_left_cancel₀ (by exact_mod_cast hρ0.ne') this)
  have hJ : IsJordanCurve (ψ '' sphere 0 ρ) := hαr ▸ isJordanCurve_range α.continuous hαinj
  refine ⟨hJ, ?_⟩
  set C := ψ '' sphere 0 ρ with hCdef
  by_contra h0C
  have hCΩ : C ⊆ ringRegion O I := fun y ⟨z, hz, hzy⟩ => hzy ▸ hψ.2.2 ▸ mem_image_of_mem ψ (hsph hz)
  -- `filledHull I` lies outside `C`
  have hfhI_conn : IsPreconnected (filledHull I) := by
    rw [← hI.closure_filledHull_sdiff]
    exact hI.isConnected_filledHull_sdiff.isPreconnected.closure
  have hfhI_disj : Disjoint (filledHull I) C :=
    disjoint_left.2 fun y hy hyC => (hCΩ hyC).2 hy
  have hIout : filledHull I ⊆ (filledHull C)ᶜ := by
    rcases inside_or_outside hJ hfhI_conn hfhI_disj with h | h
    · exact absurd (h h0).1 h0C
    · exact h
  -- `O` lies outside `C`
  have hO_disj : Disjoint O C := disjoint_left.2 fun y hy hyC => (hCΩ hyC).1.2 hy
  have hOout : O ⊆ (filledHull C)ᶜ := by
    rcases inside_or_outside hJ hO.isConnected.isPreconnected hO_disj with h | h
    · exfalso
      have hfhO := filledHull_subset_inside hJ hO h
      have hfhIO : filledHull I ⊆ filledHull O :=
        (filledHull_subset_inside hO hI hin).trans sdiff_subset
      exact hIout h0 (hfhO (hfhIO h0)).1
    · exact h
  -- so `filledHull C ⊆ Ω`
  have hfhCO : filledHull C ⊆ filledHull O := by
    have := filledHull_mono (E := ℂ) (hCΩ.trans fun y hy => hy.1.1)
    rwa [filledHull_filledHull] at this
  have hfhCΩ : filledHull C ⊆ ringRegion O I := fun y hy =>
    ⟨⟨hfhCO hy, fun hyO => hOout hyO hy⟩, fun hyI => hIout hyI hy⟩
  -- the inverse map and a compact image in the open annulus
  have hφ := hψ.symm hAo
  set φ := Function.invFunOn ψ (annulus r₁ r₂)
  have hφψ : ∀ z ∈ annulus r₁ r₂, φ (ψ z) = z := fun z hz => hψ.2.1.leftInvOn_invFunOn hz
  have hK : IsCompact (φ '' filledHull C) :=
    (isCompact_filledHull_of_isJordanCurve hJ).image_of_continuousOn
      (hφ.1.continuousOn.mono hfhCΩ)
  have hKA : φ '' filledHull C ⊆ annulus r₁ r₂ := fun z ⟨y, hy, hyz⟩ =>
    hyz ▸ hφ.2.2 ▸ mem_image_of_mem φ (hfhCΩ hy)
  have hKne : (φ '' filledHull C).Nonempty := ⟨_, mem_image_of_mem φ (subset_filledHull
    ⟨ρ, by simp [abs_of_pos hρ0], rfl⟩)⟩
  -- one half lies inside `C`
  rcases annulus_halves_opposite_sides hr₁ hρ.1 hρ.2 hψc hψ.2.1 hJ with ⟨h1, -⟩ | ⟨-, h2⟩
  · -- `ψ(r₁ < |z| < ρ)` inside `C`: the minimum modulus on the compact image is `> r₁`
    obtain ⟨p, hp, hpmin⟩ := hK.exists_isMinOn hKne continuous_norm.continuousOn
    have hpA := hKA hp
    set δ := min ((‖p‖ - r₁) / 2) ((ρ - r₁) / 2)
    have hδ : 0 < δ := lt_min (by linarith [hpA.1]) (by linarith [hρ.1])
    have hz : ((r₁ + δ : ℝ) : ℂ) ∈ annulus r₁ ρ := by
      show r₁ < ‖((r₁ + δ : ℝ) : ℂ)‖ ∧ ‖((r₁ + δ : ℝ) : ℂ)‖ < ρ
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      constructor <;> linarith [min_le_right ((‖p‖ - r₁) / 2) ((ρ - r₁) / 2)]
    have hzA : ((r₁ + δ : ℝ) : ℂ) ∈ annulus r₁ r₂ := ⟨hz.1, hz.2.trans hρ.2⟩
    have hmem : ((r₁ + δ : ℝ) : ℂ) ∈ φ '' filledHull C :=
      ⟨ψ _, (h1 (mem_image_of_mem ψ hz)).1, hφψ _ hzA⟩
    have this : ‖p‖ ≤ ‖((r₁ + δ : ℝ) : ℂ)‖ := hpmin hmem
    rw [Complex.norm_real, Real.norm_of_nonneg (show (0 : ℝ) ≤ r₁ + δ by linarith)] at this
    linarith [min_le_left ((‖p‖ - r₁) / 2) ((ρ - r₁) / 2)]
  · -- `ψ(ρ < |z| < r₂)` inside `C`: the maximum modulus on the compact image is `< r₂`
    obtain ⟨p, hp, hpmax⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
    have hpA := hKA hp
    set δ := min ((r₂ - ‖p‖) / 2) ((r₂ - ρ) / 2)
    have hδ : 0 < δ := lt_min (by linarith [hpA.2]) (by linarith [hρ.2])
    have hδ1 : δ ≤ (r₂ - ‖p‖) / 2 := min_le_left _ _
    have hδ2 : δ ≤ (r₂ - ρ) / 2 := min_le_right _ _
    have ht0 : 0 ≤ r₂ - δ := by linarith
    have hnorm : ‖((r₂ - δ : ℝ) : ℂ)‖ = r₂ - δ := by
      rw [Complex.norm_real, Real.norm_of_nonneg ht0]
    have hz : ((r₂ - δ : ℝ) : ℂ) ∈ annulus ρ r₂ := by
      show ρ < ‖((r₂ - δ : ℝ) : ℂ)‖ ∧ ‖((r₂ - δ : ℝ) : ℂ)‖ < r₂
      rw [hnorm]; constructor <;> linarith
    have hzA : ((r₂ - δ : ℝ) : ℂ) ∈ annulus r₁ r₂ := ⟨hρ.1.trans hz.1, hz.2⟩
    have hmem : ((r₂ - δ : ℝ) : ℂ) ∈ φ '' filledHull C :=
      ⟨ψ _, (h2 (mem_image_of_mem ψ hz)).1, hφψ _ hzA⟩
    have this : ‖((r₂ - δ : ℝ) : ℂ)‖ ≤ ‖p‖ := hpmax hmem
    rw [hnorm] at this
    linarith

end Thurston
