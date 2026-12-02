module

public import Thurston.Topology.PeripheralDisc
public import LiZhongQC.Lemmas.LowGenusQC
public import TauCeti.Analysis.InnerProductSpace.Hemisphere
public import TauCeti.Analysis.InnerProductSpace.Sphere.Stereographic

@[expose] public section

/-! # Simple closed curves on a sphere with at most three marks -/

open Set Metric Function Topology Module SurfaceDynamics LiZhongQC TauCeti
open scoped Manifold ContDiff InnerProductSpace

noncomputable section

namespace Thurston

private def closedDiscRetraction (z : ℂ) : ClosedDisc := ⟨(max 1 ‖z‖)⁻¹ • z, by
  have h : 0 < max 1 ‖z‖ := zero_lt_one.trans_le (le_max_left ..)
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 h.le)]
  calc
    _ ≤ (max 1 ‖z‖)⁻¹ * max 1 ‖z‖ := mul_le_mul_of_nonneg_left (le_max_right ..) (inv_nonneg.2 h.le)
    _ = 1 := inv_mul_cancel₀ h.ne'
  ⟩

private theorem continuous_closedDiscRetraction : Continuous closedDiscRetraction := by
  apply Continuous.subtype_mk
  refine (Continuous.inv₀ (continuous_const.max continuous_norm) fun z => ?_).smul continuous_id
  exact (zero_lt_one.trans_le (le_max_left 1 ‖z‖)).ne'

private theorem closedDiscRetraction_coe (z : ClosedDisc) : closedDiscRetraction z = z := by
  apply Subtype.ext
  simp [closedDiscRetraction, max_eq_left (mem_closedBall_zero_iff.1 z.2)]

set_option maxHeartbeats 800000 in
/-- A closed hemisphere in the model sphere has a continuous disc
parametrisation whose restriction to the disc is a homeomorphism onto it. -/
private theorem exists_closed_hemisphere_disc
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 3)]
    (v : sphere (0 : E) 1) :
    ∃ Φ : ℂ → sphere (0 : E) 1, Continuous Φ ∧ InjOn Φ (closedBall 0 1) ∧
      Φ '' closedBall 0 1 = {x : sphere (0 : E) 1 | 0 ≤ ⟪(x : E), (v : E)⟫_ℝ} ∧
      Φ '' sphere 0 1 = {x : sphere (0 : E) 1 | ⟪(x : E), (v : E)⟫_ℝ = 0} ∧
      ∃ D : {x : sphere (0 : E) 1 // 0 ≤ ⟪(x : E), (v : E)⟫_ℝ} ≃ₜ ClosedDisc,
        ∀ x, Φ (D x : ℂ) = x := by
  let J := complexIsometryOrthogonalSpanSingleton (ne_zero_of_mem_unit_sphere v)
  let L : ClosedDisc ≃ₜ closedBall (0 : (ℝ ∙ (v : E))ᗮ) 1 :=
    J.toHomeomorph.subtype fun z => by simp [mem_closedBall_zero_iff, J]
  let D := (hemisphereHomeomorph v).trans L.symm
  let Φ z := (D.symm (closedDiscRetraction z) : sphere (0 : E) 1)
  have hΦ (z : ClosedDisc) : Φ z = D.symm z := by simp [Φ, closedDiscRetraction_coe]
  have hboundary (x : {x : sphere (0 : E) 1 // 0 ≤ ⟪(x : E), (v : E)⟫_ℝ}) :
      (D x : ℂ) ∈ sphere (0 : ℂ) 1 ↔ ⟪(x : E), (v : E)⟫_ℝ = 0 := by
    have hnorm : ‖(D x : ℂ)‖ = ‖(hemisphereHomeomorph v x : (ℝ ∙ (v : E))ᗮ)‖ := by
      have hL (z : ClosedDisc) : ‖(L z : (ℝ ∙ (v : E))ᗮ)‖ = ‖(z : ℂ)‖ := by simp [L]
      rw [← hL, show L (D x) = hemisphereHomeomorph v x from L.apply_symm_apply _]
    rw [mem_sphere_zero_iff_norm, hnorm]
    exact norm_hemisphereHomeomorph_apply_eq_one_iff v x
  refine ⟨Φ, continuous_subtype_val.comp (D.symm.continuous.comp continuous_closedDiscRetraction),
    ?_, ?_, ?_, D, fun x => ?_⟩
  · intro z hz w hw he
    have h := D.symm.injective (Subtype.ext ((hΦ ⟨z, hz⟩).symm.trans (he.trans (hΦ ⟨w, hw⟩))))
    exact congrArg Subtype.val h
  · apply Set.ext
    intro x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (D.symm (closedDiscRetraction z)).2
    · intro hx
      refine ⟨D ⟨x, hx⟩, (D ⟨x, hx⟩).2, ?_⟩
      rw [hΦ, D.symm_apply_apply]
  · apply Set.ext
    intro x
    constructor
    · rintro ⟨z, hz, rfl⟩
      let t : ClosedDisc := ⟨z, sphere_subset_closedBall hz⟩
      have he : D (D.symm t) = t := D.apply_symm_apply t
      rw [hΦ t]
      exact (hboundary _).1 (he.symm ▸ hz)
    · intro hx
      let x' : {x : sphere (0 : E) 1 // 0 ≤ ⟪(x : E), (v : E)⟫_ℝ} := ⟨x, hx.ge⟩
      refine ⟨D x', (hboundary x').2 hx, ?_⟩
      rw [hΦ, D.symm_apply_apply]
  · rw [hΦ, D.symm_apply_apply]

set_option maxHeartbeats 1000000 in
/-- On a genus-zero surface with one to three marks, every simple loop
bounds an embedded closed disc with at most one marked point on one side. -/
theorem isEmpty_curveRep_of_genus_zero_at_most_three_marks
    {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    {A : Finset S} (hg : HasGenus S 0) (hpos : 0 < A.card) (hA : A.card ≤ 3) :
    IsEmpty (CurveRep A) := by
  classical
  refine ⟨fun γ => ?_⟩
  obtain ⟨c, -⟩ := LiZhongQC.s24q_sphere_model hg
  let E := EuclideanSpace ℝ (Fin 3)
  letI : Fact (finrank ℝ E = 3) := ⟨by simp [E]⟩
  let v₀ : sphere (0 : E) 1 := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype.some
  obtain ⟨K, -, -⟩ := exists_onePoint_homeomorph_sphere_preimage_inner_eq_zero v₀
  let m : S ≃ₜ sphere (0 : E) 1 := c.trans K
  let γs : C(Circle, sphere (0 : E) 1) :=
    ⟨fun t => m (γ.loop t : S), m.continuous.comp (continuous_subtype_val.comp γ.loop.continuous)⟩
  have hγs : Injective γs := fun _ _ he => γ.simple (Subtype.ext (m.injective he))
  have hc : IsJordanCurve (range γs) := isJordanCurve_range γs.continuous hγs
  obtain ⟨y, hyA⟩ := Finset.card_pos.1 hpos
  have hy : y ∉ range (fun t => (γ.loop t : S)) := by
    rintro ⟨t, ht⟩
    change (γ.loop t : S) = y at ht
    exact (γ.loop t).2 (ht.symm ▸ hyA)
  let v := m y
  have hv : v ∉ range γs := by
    rintro ⟨t, ht⟩
    exact hy ⟨t, m.injective ht⟩
  obtain ⟨H, -, hH⟩ := hc.exists_homeomorph_image_inner_eq_zero hv
  let f : S ≃ₜ sphere (0 : E) 1 := m.trans H.symm
  have hs (x : S) : ⟪(f x : E), (v : E)⟫_ℝ = 0 ↔ x ∈ range (fun t => (γ.loop t : S)) := by
    constructor
    · intro hx
      have hm : m x ∈ H '' {z : sphere (0 : E) 1 | ⟪(z : E), (v : E)⟫_ℝ = 0} :=
        ⟨f x, hx, H.apply_symm_apply (m x)⟩
      rw [hH] at hm
      obtain ⟨t, ht⟩ := hm
      exact ⟨t, m.injective ht⟩
    · rintro ⟨t, rfl⟩
      obtain ⟨z, hz, he⟩ : γs t ∈ H '' {z : sphere (0 : E) 1 | ⟪(z : E), (v : E)⟫_ℝ = 0} :=
        hH.symm ▸ mem_range_self t
      change ⟪(H.symm (γs t) : E), (v : E)⟫_ℝ = 0
      rw [← he, H.symm_apply_apply]
      exact hz
  have hnz {x : S} (hx : x ∈ A) : ⟪(f x : E), (v : E)⟫_ℝ ≠ 0 := by
    intro he
    obtain ⟨t, rfl⟩ := (hs x).1 he
    exact (γ.loop t).2 hx
  let P (x : S) := 0 ≤ ⟪(f x : E), (v : E)⟫_ℝ
  have hsplit := Finset.card_filter_add_card_filter_not (s := A) P
  have hside : ∃ w : sphere (0 : E) 1,
      (∀ x, ⟪(f x : E), (v : E)⟫_ℝ = 0 → ⟪(f x : E), (w : E)⟫_ℝ = 0) ∧
      (∀ x ∈ A, ⟪(f x : E), (w : E)⟫_ℝ ≠ 0) ∧
      (∀ x y, x ∈ A → y ∈ A → 0 ≤ ⟪(f x : E), (w : E)⟫_ℝ →
        0 ≤ ⟪(f y : E), (w : E)⟫_ℝ → x = y) := by
    by_cases hp : (A.filter P).card ≤ 1
    · exact ⟨v, fun _ h => h, fun _ => hnz, fun x y hx hy hxp hyp =>
        Finset.card_le_one_iff.1 hp (Finset.mem_filter.2 ⟨hx, hxp⟩) (Finset.mem_filter.2 ⟨hy, hyp⟩)⟩
    · have hq : (A.filter fun x => ¬ P x).card ≤ 1 := by omega
      let w : sphere (0 : E) 1 := ⟨-(v : E), by simpa [mem_sphere_zero_iff_norm] using v.2⟩
      have hw (x : S) : ⟪(f x : E), (w : E)⟫_ℝ = -⟪(f x : E), (v : E)⟫_ℝ := inner_neg_right ..
      refine ⟨w, fun x h => by simp [hw, h], fun x hx => by simpa [hw] using hnz hx, ?_⟩
      intro x y hx hy hxp hyp
      have hneg (a : S) (ha : a ∈ A) (ha' : 0 ≤ ⟪(f a : E), (w : E)⟫_ℝ) : ¬ P a := by
        have hle := neg_nonneg.1 (hw a ▸ ha')
        exact not_le.2 (lt_of_le_of_ne hle (hnz ha))
      exact Finset.card_le_one_iff.1 hq (Finset.mem_filter.2 ⟨hx, hneg x hx hxp⟩)
        (Finset.mem_filter.2 ⟨hy, hneg y hy hyp⟩)
  obtain ⟨w, hw, hwnz, hwone⟩ := hside
  obtain ⟨Φ, hΦc, hΦi, hΦdisk, hΦbdry, D, hD⟩ := exists_closed_hemisphere_disc w
  let b := f.symm ∘ Φ
  have hγw (t : Circle) : ⟪(f (γ.loop t : S) : E), (w : E)⟫_ℝ = 0 :=
    hw _ ((hs _).2 (mem_range_self t))
  let e (t : Circle) : {x : sphere (0 : E) 1 // 0 ≤ ⟪(x : E), (w : E)⟫_ℝ} :=
    ⟨f (γ.loop t : S), (hγw t).ge⟩
  let a : C(Circle, ℂ) := ⟨fun t => (D (e t) : ℂ),
    continuous_subtype_val.comp (D.continuous.comp
      ((f.continuous.comp (continuous_subtype_val.comp γ.loop.continuous)).subtype_mk _))⟩
  have ha (t : Circle) : b (a t) = (γ.loop t : S) := by
    change f.symm (Φ (D (e t) : ℂ)) = _
    rw [hD]
    exact f.symm_apply_apply _
  have hb (t : Circle) : a t ∈ sphere (0 : ℂ) 1 := by
    obtain ⟨z, hz, he⟩ : f (γ.loop t : S) ∈ Φ '' sphere 0 1 := hΦbdry.symm ▸ hγw t
    have heq : a t = z := hΦi (D (e t)).2 (sphere_subset_closedBall hz) ((hD _).trans he.symm)
    rwa [heq]
  have hbc : Continuous b := f.symm.continuous.comp hΦc
  have hbi : InjOn b (closedBall (0 : ℂ) 1) := f.symm.injective.comp_injOn hΦi
  have hmark (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) :
      0 ≤ ⟪(f (b z) : E), (w : E)⟫_ℝ := by
    change 0 ≤ ⟪(f (f.symm (Φ z)) : E), (w : E)⟫_ℝ
    rw [f.apply_symm_apply]
    show Φ z ∈ {x : sphere (0 : E) 1 | 0 ≤ ⟪(x : E), (w : E)⟫_ℝ}
    rw [← hΦdisk]
    exact mem_image_of_mem Φ hz
  by_cases hm : ∃ z ∈ closedBall (0 : ℂ) 1, b z ∈ A
  · obtain ⟨z, hz, hzA⟩ := hm
    have hzi : ‖z‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.1 hz) fun he => by
      apply hwnz _ hzA
      have hmem : Φ z ∈ {x : sphere (0 : E) 1 | ⟪(x : E), (w : E)⟫_ℝ = 0} :=
        hΦbdry ▸ mem_image_of_mem Φ (mem_sphere_zero_iff_norm.2 he)
      change ⟪(f (f.symm (Φ z)) : E), (w : E)⟫_ℝ = 0
      rwa [f.apply_symm_apply]
    exact γ.nonperipheral ⟨b z, hzA, peripheral_of_disc γ.loop hbc hbi
      (fun u hu huA => hwone _ _ huA hzA (hmark u hu) (hmark z hz)) hzi rfl a hb ha⟩
  · exact not_essential_of_disc γ.loop hbc (fun z hz hzA => hm ⟨z, hz, hzA⟩) a hb ha γ.essential

/-- The three-marked case of the sphere curve exclusion. -/
theorem isEmpty_curveRep_of_genus_zero_three_marks
    {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    {A : Finset S} (hg : HasGenus S 0) (hA : A.card = 3) : IsEmpty (CurveRep A) :=
  isEmpty_curveRep_of_genus_zero_at_most_three_marks hg (by omega) hA.le

end Thurston
