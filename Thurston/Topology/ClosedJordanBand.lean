module

public import Thurston.Topology.RingRegion
public import TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies
public import TauCeti.Analysis.Normed.Module.Ball.Retraction

@[expose] public section

/-! # Retraction onto the closed band between nested Jordan curves -/

open Set Function Topology Metric TauCeti

noncomputable section
namespace Thurston

/-- Push outward in an inner Schoenflies chart and inward in an outer
one. This retracts the plane punctured at any chosen interior point
onto the whole closed band, keeping both boundary circles fixed. -/
theorem exists_retraction_closed_nested_jordan_band
    {C D : Set ℂ} (hC : IsJordanCurve C) (hD : IsJordanCurve D)
    (hDC : D ⊆ filledHull C \ C)
    {p : ℂ} (hp : p ∈ filledHull D \ D) :
    ∃ R : C(↥({p}ᶜ : Set ℂ), ↥(filledHull C \ (filledHull D \ D))),
      ∀ x : ↥({p}ᶜ : Set ℂ), (x : ℂ) ∈ filledHull C \ (filledHull D \ D) →
        (R x : ℂ) = x := by
  obtain ⟨a, ha₀, -, haB, -⟩ := hD.exists_homeomorph_image_sphere_of_mem hp
  obtain ⟨b, hbS, -, hbD⟩ := hC.exists_homeomorph_image_sphere
  have hI (x : ℂ) : x ∈ filledHull D \ D ↔ ‖a.symm x‖ < 1 := by
    rw [← haB]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [a.symm_apply_apply]
      exact mem_ball_zero_iff.1 hz
    · intro hx
      exact ⟨a.symm x, mem_ball_zero_iff.2 hx, a.apply_symm_apply x⟩
  have hO (x : ℂ) : x ∈ filledHull C ↔ ‖b.symm x‖ ≤ 1 := by
    rw [← hbD]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [b.symm_apply_apply]
      exact mem_closedBall_zero_iff.1 hz
    · intro hx
      exact ⟨b.symm x, mem_closedBall_zero_iff.2 hx, b.apply_symm_apply x⟩
  let w (x : ↥({p}ᶜ : Set ℂ)) := a.symm x
  have hw : Continuous w := a.symm.continuous.comp continuous_subtype_val
  have hwpos (x : ↥({p}ᶜ : Set ℂ)) : 0 < ‖w x‖ := by
    apply norm_pos_iff.2
    intro hx
    exact x.2 ((a.symm_apply_eq.1 hx).trans ha₀)
  let L (x : ↥({p}ᶜ : Set ℂ)) := a ((max 1 ‖w x‖⁻¹) • w x)
  have hLc : Continuous L :=
    a.continuous.comp ((continuous_const.max (hw.norm.inv₀ fun x => (hwpos x).ne')).smul hw)
  have hL (x : ↥({p}ᶜ : Set ℂ)) : L x ∉ filledHull D \ D := by
    rw [hI]
    change ¬ ‖a.symm (a ((max 1 ‖w x‖⁻¹) • w x))‖ < 1
    rw [a.symm_apply_apply, norm_smul, Real.norm_of_nonneg (zero_le_one.trans (le_max_left ..)),
      max_mul_of_nonneg _ _ (norm_nonneg _), one_mul, inv_mul_cancel₀ (hwpos x).ne']
    exact not_lt_of_ge (le_max_right _ _)
  have hLfix (x : ↥({p}ᶜ : Set ℂ)) (hx : (x : ℂ) ∉ filledHull D \ D) : L x = x := by
    have hx' : 1 ≤ ‖w x‖ := le_of_not_gt ((hI _).not.mp hx)
    change a ((max 1 ‖w x‖⁻¹) • w x) = x
    rw [max_eq_left ((inv_le_one₀ (hwpos x)).2 hx'), one_smul]
    exact a.apply_symm_apply x
  let U (x : ℂ) := b (radialRetraction 1 (b.symm x))
  have hUc : Continuous U :=
    b.continuous.comp ((lipschitzWith_radialRetraction (E := ℂ) zero_le_one).continuous.comp b.symm.continuous)
  have hU (x : ℂ) : U x ∈ filledHull C := by
    rw [← hbD]
    exact ⟨radialRetraction 1 (b.symm x), radialRetraction_mem_closedBall zero_le_one _, rfl⟩
  have hUfix (x : ℂ) (hx : x ∈ filledHull C) : U x = x := by
    change b (radialRetraction 1 (b.symm x)) = x
    rw [radialRetraction_of_norm_le ((hO x).1 hx), b.apply_symm_apply]
  have hUboundary (x : ℂ) (hx : x ∉ filledHull C) : U x ∈ C := by
    rw [← hbS]
    refine ⟨radialRetraction 1 (b.symm x), mem_sphere_zero_iff_norm.2 ?_, rfl⟩
    rw [norm_radialRetraction zero_le_one]
    exact min_eq_right (le_of_not_ge ((hO _).not.mp hx))
  have hBand (x : ↥({p}ᶜ : Set ℂ)) :
      U (L x) ∈ filledHull C \ (filledHull D \ D) := by
    refine ⟨hU _, ?_⟩
    by_cases hx : L x ∈ filledHull C
    · rw [hUfix _ hx]
      exact hL x
    · intro h
      exact ((filledHull_subset_inside hC hD hDC) h.1).2 (hUboundary _ hx)
  refine ⟨⟨fun x => ⟨U (L x), hBand x⟩, (hUc.comp hLc).subtype_mk hBand⟩, ?_⟩
  intro x hx
  change U (L x) = x
  rw [hLfix x hx.2, hUfix _ hx.1]

end Thurston
