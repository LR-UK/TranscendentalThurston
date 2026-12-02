module

public import Thurston.Levy.CompactFilledCover

@[expose] public section

/-! # Radially removing a smaller punctured disc -/

open Set Function Metric Topology TauCeti
noncomputable section
namespace Thurston

local notation "𝔻" => Set.Elem (ball (0 : ℂ) 1)
local notation "𝔻*" => Set.Elem (ball (0 : ℂ) 1 \ {0})

/-- The punctured disc retracts onto the part with radius at least
\(r\), by moving each point radially out to the circle if needed. -/
def puncturedDiscRadialRetraction {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) : C(𝔻*, 𝔻*) := by
  let g (z : 𝔻*) : ℂ := (max r ‖(z : ℂ)‖ / ‖(z : ℂ)‖ : ℝ) • (z : ℂ)
  have hz (z : 𝔻*) : 0 < ‖(z : ℂ)‖ := norm_pos_iff.2 z.2.2
  have hg (z : 𝔻*) : ‖g z‖ = max r ‖(z : ℂ)‖ := by
    change ‖(max r ‖(z : ℂ)‖ / ‖(z : ℂ)‖ : ℝ) • (z : ℂ)‖ = _
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hr.le.trans (le_max_left _ _)) (hz z).le)]
    exact div_mul_cancel₀ _ (hz z).ne'
  have hMem (z : 𝔻*) : g z ∈ ball (0 : ℂ) 1 \ {0} := by
    have hz₁ : ‖(z : ℂ)‖ < 1 := by simpa using z.2.1
    refine ⟨mem_ball_zero_iff.2 (hg z ▸ max_lt hr₁ hz₁), ?_⟩
    change g z ≠ 0
    exact norm_pos_iff.1 (by rw [hg]; exact hr.trans_le (le_max_left _ _))
  have h : Continuous (fun z : 𝔻* => max r ‖(z : ℂ)‖ / ‖(z : ℂ)‖) :=
    (continuous_const.max continuous_subtype_val.norm).div continuous_subtype_val.norm
    (fun z : 𝔻* => (hz z).ne')
  exact ⟨fun z => ⟨g z, hMem z⟩, (h.smul continuous_subtype_val).subtype_mk hMem⟩

theorem norm_puncturedDiscRadialRetraction {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) (z : 𝔻*) :
    ‖(puncturedDiscRadialRetraction hr hr₁ z : ℂ)‖ = max r ‖(z : ℂ)‖ := by
  have hz : 0 < ‖(z : ℂ)‖ := norm_pos_iff.2 z.2.2
  unfold puncturedDiscRadialRetraction
  change ‖(max r ‖(z : ℂ)‖ / ‖(z : ℂ)‖ : ℝ) • (z : ℂ)‖ = _
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hr.le.trans (le_max_left _ _)) hz.le)]
  exact div_mul_cancel₀ _ hz.ne'

theorem puncturedDiscRadialRetraction_eq_self {r : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    (z : 𝔻*) (hz : r ≤ ‖(z : ℂ)‖) :
    puncturedDiscRadialRetraction hr hr₁ z = z := by
  unfold puncturedDiscRadialRetraction
  apply Subtype.ext
  change (max r ‖(z : ℂ)‖ / ‖(z : ℂ)‖ : ℝ) • (z : ℂ) = (z : ℂ)
  rw [max_eq_right hz, div_self (norm_ne_zero_iff.2 z.2.2), one_smul]

/-- The image of a smaller closed punctured disc is closed in the
punctured surface, using the compact disc of its Hausdorff filling. -/
theorem isClosed_small_punctured_cap
    {X J : Type*} [TopologicalSpace X] (φ : J → 𝔻* → X)
    [T2Space (PunctureFilling φ)]
    (j : J) {r : ℝ} (hr : r < 1) :
    IsClosed (φ j '' {z : 𝔻* | ‖(z : ℂ)‖ ≤ r}) := by
  let K : Set 𝔻 := Subtype.val ⁻¹' closedBall (0 : ℂ) r
  have hK : IsCompact K := IsEmbedding.subtypeVal.isCompact_preimage'
    (isCompact_closedBall _ _) (fun z hz => ⟨⟨z, closedBall_subset_ball hr hz⟩, rfl⟩)
  have hc : IsClosed (PunctureFilling.disc φ j '' K) :=
    (hK.image (PunctureFilling.continuous_disc j)).isClosed
  have hp := hc.preimage (PunctureFilling.continuous_incl (φ := φ))
  rw [PunctureFilling.incl_preimage_image_disc] at hp
  have he : inclusion (sdiff_subset : ball (0 : ℂ) 1 \ {0} ⊆ ball (0 : ℂ) 1) ⁻¹' K =
      {z : 𝔻* | ‖(z : ℂ)‖ ≤ r} := by
    apply Set.ext
    intro z
    change (z : ℂ) ∈ closedBall (0 : ℂ) r ↔ ‖(z : ℂ)‖ ≤ r
    rw [mem_closedBall, dist_zero_right]
  rwa [he] at hp

end Thurston
