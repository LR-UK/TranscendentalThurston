module

public import Thurston.PartialMap.LiftIntersection
public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import Mathlib.Topology.OpenPartialHomeomorph.Basic

@[expose] public section

/-! # A positive intersection with a cap core forces a collar crossing -/

open Set Function Metric Topology Filter
open scoped unitInterval

noncomputable section

namespace Thurston

/-- Any loop in a coordinate annulus can be homotoped within that
annulus to a loop on a specified intermediate circle. -/
theorem exists_homotopic_loop_on_intermediate_circle
    {X : Type*} [TopologicalSpace X]
    (e : OpenPartialHomeomorph ℂ X) {r R s : ℝ} (hr : 0 ≤ r) (hrs : r < s) (hsR : s < R)
    (hsrc : ball (0 : ℂ) R \ closedBall 0 r ⊆ e.source)
    (γ : C(Circle, X)) (hγ : ∀ t, γ t ∈ e '' (ball (0 : ℂ) R \ closedBall 0 r)) :
    ∃ δ : C(Circle, X), γ.Homotopic δ ∧ range δ ⊆ e '' sphere 0 s := by
  let V := ball (0 : ℂ) R \ closedBall 0 r
  have hgt (t : Circle) : γ t ∈ e.target := by
    obtain ⟨x, hx, he⟩ := hγ t
    exact he ▸ e.map_source (hsrc hx)
  let w (t : Circle) := e.symm (γ t)
  have hw (t : Circle) : w t ∈ V := by
    obtain ⟨z, hz, he⟩ := hγ t
    change e.symm (γ t) ∈ V
    rw [← he, e.left_inv (hsrc hz)]
    exact hz
  have hNorm (t : Circle) : r < ‖w t‖ ∧ ‖w t‖ < R :=
    ⟨lt_of_not_ge fun h => (hw t).2 (mem_closedBall_zero_iff.2 h),
      mem_ball_zero_iff.1 (hw t).1⟩
  let P := homeomorphUnitSphereProd ℂ
  let w₀ : Circle → ↥({0}ᶜ : Set ℂ) := fun t =>
    ⟨w t, norm_pos_iff.1 (hr.trans_lt (hNorm t).1)⟩
  have hwc : Continuous w := e.symm.continuousOn.comp_continuous γ.continuous hgt
  have hw₀ : Continuous w₀ := hwc.subtype_mk _
  let u (t : Circle) := (P (w₀ t)).1
  have hu : Continuous u := continuous_fst.comp (P.continuous.comp hw₀)
  let R' (p : I × Circle) := (1 - (p.1 : ℝ)) * ‖w p.2‖ + (p.1 : ℝ) * s
  have hR' (p : I × Circle) : r < R' p ∧ R' p < R := by
    have ha : 0 ≤ 1 - (p.1 : ℝ) := sub_nonneg.2 p.1.2.2
    have hb : 0 ≤ (p.1 : ℝ) := p.1.2.1
    have hab : (1 - (p.1 : ℝ)) + (p.1 : ℝ) = 1 := by ring
    have h := hNorm p.2
    refine ⟨?_, ?_⟩
    · by_cases hb0 : (p.1 : ℝ) = 0
      · simpa [R', hb0] using h.1
      · have hmul := add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h.1.le ha)
          (mul_lt_mul_of_pos_left hrs (lt_of_le_of_ne hb (Ne.symm hb0)))
        dsimp [R']
        linarith
    · by_cases hb0 : (p.1 : ℝ) = 0
      · simpa [R', hb0] using h.2
      · have hmul := add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h.2.le ha)
          (mul_lt_mul_of_pos_left hsR (lt_of_le_of_ne hb (Ne.symm hb0)))
        dsimp [R']
        linarith
  let G (p : I × Circle) : ℂ := R' p • (u p.2 : ℂ)
  have hG (p : I × Circle) : G p ∈ V := by
    have he : ‖G p‖ = R' p := by
      change ‖R' p • (u p.2 : ℂ)‖ = R' p
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr.trans_lt (hR' p).1),
        mem_sphere_zero_iff_norm.1 (u p.2).2, mul_one]
    exact ⟨mem_ball_zero_iff.2 (he.symm ▸ (hR' p).2),
      fun h => (hR' p).1.not_ge (he ▸ mem_closedBall_zero_iff.1 h)⟩
  have hGc : Continuous G := by
    have hcoef : Continuous R' := by dsimp [R']; fun_prop
    exact hcoef.smul ((continuous_subtype_val.comp hu).comp continuous_snd)
  let H : C(I × Circle, X) :=
    ⟨e ∘ G, e.continuousOn.comp_continuous hGc (fun p => hsrc (hG p))⟩
  let δ : C(Circle, X) := H.comp ⟨fun z => (1, z), by fun_prop⟩
  have hG0 (z : Circle) : G (0, z) = w z := by
    have h := congrArg (fun x : ↥({0}ᶜ : Set ℂ) => (x : ℂ)) (P.symm_apply_apply (w₀ z))
    change (P.symm (P (w₀ z)) : ℂ) = w z at h
    rw [homeomorphUnitSphereProd_symm_apply_coe, homeomorphUnitSphereProd_apply_snd_coe] at h
    change ‖w z‖ • (u z : ℂ) = w z at h
    simpa [G, R'] using h
  have hG1 (z : Circle) : G (1, z) ∈ sphere (0 : ℂ) s := by
    apply mem_sphere_zero_iff_norm.2
    have hs : 0 < s := hr.trans_lt hrs
    change ‖R' (1, z) • (u z : ℂ)‖ = s
    have he : R' (1, z) = s := by simp [R']
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos hs,
      mem_sphere_zero_iff_norm.1 (u z).2, mul_one]
  refine ⟨δ, ⟨⟨H, fun z => ?_, fun z => rfl⟩⟩, ?_⟩
  · change e (G (0, z)) = γ z
    rw [hG0]
    exact e.right_inv (hgt z)
  · rintro _ ⟨z, rfl⟩
    exact mem_image_of_mem e (hG1 z)

/-- A representative whose class intersects the central circle
must meet that circle and leave the annular band. Otherwise radial
deformation gives a representative on a disjoint parallel circle. -/
theorem exists_core_hit_and_annulus_exit_of_ne_zero_intersection
    {X : Type*} [TopologicalSpace X]
    (e : OpenPartialHomeomorph ℂ X) {r m R : ℝ} (hr : 0 ≤ r)
    (hrm : r < m) (hmR : m < R)
    (hsrc : ball (0 : ℂ) R \ closedBall 0 r ⊆ e.source)
    (α β : C(Circle, X)) (hα : range α = e '' sphere 0 m)
    (h : loopInt β α ≠ 0) :
    (∃ a, β a ∈ range α) ∧ (∃ b, β b ∉ e '' (ball (0 : ℂ) R \ closedBall 0 r)) := by
  constructor
  · by_contra! hn
    apply h
    refine loopInt_eq_zero_iff_exists_disjoint.2 ⟨β, α, ContinuousMap.Homotopic.refl _,
      ContinuousMap.Homotopic.refl _, Set.disjoint_left.2 ?_⟩
    rintro x ⟨a, he⟩ hx
    exact hn a (he.symm ▸ hx)
  · by_contra! hn
    obtain ⟨s, hms, hsR⟩ := exists_between hmR
    obtain ⟨δ, hδ, hδS⟩ := exists_homotopic_loop_on_intermediate_circle e hr (hrm.trans hms) hsR hsrc β hn
    apply h
    refine loopInt_eq_zero_iff_exists_disjoint.2
      ⟨δ, α, hδ.symm, ContinuousMap.Homotopic.refl _, Set.disjoint_left.2 ?_⟩
    intro x hxδ hxα
    obtain ⟨z, hz, he⟩ := hδS hxδ
    obtain ⟨w, hw, hwx⟩ := hα ▸ hxα
    have hs (a : ℝ) (ha : r < a) (ha' : a < R) :
        sphere (0 : ℂ) a ⊆ ball (0 : ℂ) R \ closedBall 0 r := fun u hu =>
      ⟨sphere_subset_ball ha' hu, fun h' => ha.not_ge
        ((mem_sphere_zero_iff_norm.1 hu) ▸ mem_closedBall_zero_iff.1 h')⟩
    have hzEq : z = w :=
      e.injOn (hsrc (hs s (hrm.trans hms) hsR hz)) (hsrc (hs m hrm hmR hw)) (he.trans hwx.symm)
    exact hms.ne ((mem_sphere_zero_iff_norm.1 hw).symm.trans
      ((congrArg norm hzEq).symm.trans (mem_sphere_zero_iff_norm.1 hz)))

end Thurston
