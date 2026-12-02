module

public import LiZhongQC.Lemmas.S32wAnnulusEnd
public import Thurston.Modulus.CurveModulus

@[expose] public section

/-! # Schwarz reflection across a round collar -/

open Set Metric Complex Function Topology Filter LiZhongQC
open scoped ComplexConjugate
noncomputable section

namespace Thurston

/-- Reflection of an injective interior round collar gives an injective
holomorphic extension to the reflected annulus. -/
theorem exists_reflected_inside_circle_collar
    {f : ℂ → ℂ} {a : ℝ} (ha : 0 < a) (ha₁ : a < 1)
    (hf : DifferentiableOn ℂ f (annulus a 1))
    (hc : ContinuousOn f {z : ℂ | a < ‖z‖ ∧ ‖z‖ ≤ 1})
    (hi : InjOn f {z : ℂ | a < ‖z‖ ∧ ‖z‖ ≤ 1})
    (h₀ : ∀ z, a < ‖z‖ → ‖z‖ ≤ 1 → f z ≠ 0)
    (hIn : ∀ z ∈ annulus a 1, ‖f z‖ < 1)
    (hBd : ∀ z, ‖z‖ = 1 → ‖f z‖ = 1) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (annulus a a⁻¹) ∧ InjOn F (annulus a a⁻¹) ∧
      EqOn F f {z : ℂ | ‖z‖ ≤ 1} ∧ ∀ z ∈ annulus a a⁻¹, F z ≠ 0 := by
  let F (z : ℂ) := if ‖z‖ ≤ 1 then f z else circleReflect (f (circleReflect z))
  let U := annulus a a⁻¹
  have haI : 1 < a⁻¹ := (one_lt_inv₀ ha).2 ha₁
  have hUo : IsOpen U := isOpen_annulus _ _
  have hR (z : ℂ) (hz : z ∈ U) : circleReflect z ∈ U := by
    refine ⟨?_, ?_⟩ <;> rw [norm_circleReflect]
    · exact (lt_inv_comm₀ ha (ha.trans hz.1)).2 hz.2
    · exact (inv_lt_inv₀ (ha.trans hz.1) ha).2 hz.1
  have hs (z : ℂ) (hz : z ∈ U) (hz₁ : 1 < ‖z‖) : circleReflect z ∈ annulus a 1 :=
    ⟨(hR z hz).1, by rw [norm_circleReflect]; exact inv_lt_one_of_one_lt₀ hz₁⟩
  have hExt (z : ℂ) (hz : z ∈ U) (hz₁ : 1 < ‖z‖) : 1 < ‖F z‖ := by
    have ht := hs z hz hz₁
    change 1 < ‖(if ‖z‖ ≤ 1 then f z else circleReflect (f (circleReflect z)))‖
    rw [ite_eq_right hz₁.not_ge, norm_circleReflect, one_lt_inv₀
      (norm_pos_iff.2 (h₀ _ ht.1 ht.2.le))]
    exact hIn _ ht
  have hUA : IsCircleSymmetricNbhd U (sphere (0 : ℂ) 1) := by
    refine ⟨hUo, ?_, hR⟩
    ext z
    constructor
    · exact fun h => h.2
    · intro hz
      have hn := mem_sphere_zero_iff_norm.1 hz
      exact ⟨⟨hn ▸ ha₁, hn ▸ haI⟩, hz⟩
  have hfu : U ∩ unitDisc ⊆ annulus a 1 := fun z hz => ⟨hz.1.1, mem_ball_zero_iff.1 hz.2⟩
  have hfc : ContinuousOn f (U ∩ unitDisc ∪ sphere (0 : ℂ) 1) := hc.mono (by
    rintro z (hz | hz)
    · exact ⟨(hfu hz).1, (hfu hz).2.le⟩
    · have hn := mem_sphere_zero_iff_norm.1 hz
      exact ⟨hn ▸ ha₁, hn.le⟩)
  have hF (z : ℂ) (hz : z ∈ U) (hz₁ : ‖z‖ ≤ 1) : F z = f z := ite_eq_left hz₁
  have hFb (z : ℂ) (hz : z ∈ U) (hz₁ : ‖z‖ ≤ 1) : ‖F z‖ ≤ 1 := by
    rw [hF z hz hz₁]
    rcases hz₁.lt_or_eq with h | h
    · exact (hIn _ ⟨hz.1, h⟩).le
    · exact (hBd _ h).le
  refine ⟨F, ?_, ?_, fun _ hz => ite_eq_left hz, ?_⟩
  · intro z hz
    apply DifferentiableAt.differentiableWithinAt
    rcases lt_trichotomy ‖z‖ 1 with h | h | h
    · refine (hf.differentiableAt ((isOpen_annulus _ _).mem_nhds ⟨hz.1, h⟩)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with w hw
      exact ite_eq_left hw.le
    · exact differentiableAt_circleReflectExtend_norm_one_of_mem_arc hUA (hf.mono hfu) hfc
        (fun w hw => hBd w (mem_sphere_zero_iff_norm.1 hw)) (mem_sphere_zero_iff_norm.2 h)
    · have hz₀ : z ≠ 0 := by
        intro he
        rw [he, norm_zero] at h
        exact zero_lt_one.not_gt h
      have har := hs z hz h
      have harg : conj (z⁻¹) = circleReflect z := by simp [circleReflect]
      have hzd : DifferentiableAt ℂ f (conj (z⁻¹)) :=
        harg.symm ▸ hf.differentiableAt ((isOpen_annulus _ _).mem_nhds har)
      have hD : DifferentiableAt ℂ (fun w => conj (f (conj (w⁻¹)))) z := by
        have hh := hzd.conj_conj
        rw [conj_conj] at hh
        exact hh.comp z (differentiableAt_id.inv hz₀)
      have hn : conj (f (conj (z⁻¹))) ≠ 0 := by
        rw [map_ne_zero, harg]
        exact h₀ _ har.1 har.2.le
      refine (hD.inv hn).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h] with w hw
      simp [F, hw.not_ge, circleReflect]
  · intro x hx y hy hxy
    by_cases h₁ : ‖x‖ ≤ 1 <;> by_cases h₂ : ‖y‖ ≤ 1
    · exact hi ⟨hx.1, h₁⟩ ⟨hy.1, h₂⟩ (by rwa [hF x hx h₁, hF y hy h₂] at hxy)
    · have h' := hExt y hy (lt_of_not_ge h₂)
      rw [← hxy] at h'
      exact (h'.not_ge (hFb x hx h₁)).elim
    · have h' := hExt x hx (lt_of_not_ge h₁)
      rw [hxy] at h'
      exact (h'.not_ge (hFb y hy h₂)).elim
    · have hX := hs x hx (lt_of_not_ge h₁)
      have hY := hs y hy (lt_of_not_ge h₂)
      have he : circleReflect (f (circleReflect x)) = circleReflect (f (circleReflect y)) := by
        simpa [F, h₁, h₂] using hxy
      have h'e := congrArg circleReflect he
      rw [circleReflect_circleReflect (h₀ _ hX.1 hX.2.le),
        circleReflect_circleReflect (h₀ _ hY.1 hY.2.le)] at h'e
      have hh := congrArg circleReflect (hi ⟨hX.1, hX.2.le⟩ ⟨hY.1, hY.2.le⟩ h'e)
      rw [circleReflect_circleReflect (norm_pos_iff.1 (ha.trans hx.1)),
        circleReflect_circleReflect (norm_pos_iff.1 (ha.trans hy.1))] at hh
      exact hh
  · intro z hz
    by_cases h : ‖z‖ ≤ 1
    · rw [hF z hz h]
      exact h₀ _ hz.1 h
    · exact norm_pos_iff.1 (zero_lt_one.trans (hExt z hz (lt_of_not_ge h)))

/-- A conformal map between exterior round collars extends holomorphically
and injectively across the unit circle if the two inner ends correspond. -/
theorem exists_reflected_outside_circle_collar
    {R R' : ℝ} (hR : 1 < R) (hR' : 1 < R') {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (annulus 1 R)) (hi : InjOn f (annulus 1 R))
    (hmap : MapsTo f (annulus 1 R) (annulus 1 R'))
    (hend : ∀ ε > 0, ∃ δ > 0, ∀ z ∈ annulus 1 R, ‖z‖ < 1 + δ → ‖f z‖ < 1 + ε)
    (hend' : ∀ δ > 0, ∃ ε > 0, ∀ w ∈ annulus 1 R', ‖w‖ < 1 + ε →
      ∃ z ∈ annulus 1 R, ‖z‖ < 1 + δ ∧ f z = w) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (annulus R⁻¹ R) ∧ InjOn F (annulus R⁻¹ R) ∧
      EqOn F f (annulus 1 R) ∧ (∀ z ∈ annulus R⁻¹ R, F z ≠ 0) ∧ F '' sphere 0 1 = sphere 0 1 := by
  have hR₀ : 0 < R := zero_lt_one.trans hR
  have ha : 0 < R⁻¹ := inv_pos.mpr hR₀
  have ha₁ : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR
  have hQC : IsKQC f (annulus 1 R) 1 :=
    isKQC_one_of_conformal (isOpen_annulus _ _) ⟨hf, hi, rfl⟩
  obtain ⟨g, hgf, hgc, hgs, hgi⟩ := s32w_qc_annulus_end_extends hR hR' hQC hmap hend hend'
  let τ (z : ℂ) := (g z⁻¹)⁻¹
  have hInv₁ : MapsTo (fun z : ℂ => z⁻¹) (annulus R⁻¹ 1) (annulus 1 R) := by
    intro z hz
    have hz₀ := ha.trans hz.1
    change 1 < ‖z⁻¹‖ ∧ ‖z⁻¹‖ < R
    rw [norm_inv]
    exact ⟨(one_lt_inv₀ hz₀).2 hz.2,
      inv_inv R ▸ (inv_lt_inv₀ hz₀ ha).2 hz.1⟩
  have hInv₂ : MapsTo (fun z : ℂ => z⁻¹) (annulus 1 R) (annulus R⁻¹ 1) := by
    intro z hz
    change R⁻¹ < ‖z⁻¹‖ ∧ ‖z⁻¹‖ < 1
    rw [norm_inv]
    exact ⟨(inv_lt_inv₀ hR₀ (zero_lt_one.trans hz.1)).2 hz.2, inv_lt_one_of_one_lt₀ hz.1⟩
  have hInvS : MapsTo (fun z : ℂ => z⁻¹) (sphere 0 1) (sphere 0 1) := by
    intro z hz
    rw [mem_sphere_zero_iff_norm, norm_inv, mem_sphere_zero_iff_norm.1 hz, inv_one]
  have hG (z : ℂ) (hz : z ∈ annulus 1 R) : 1 < ‖g z‖ := hgf hz ▸ (hmap hz).1
  have hGB (z : ℂ) (hz : z ∈ sphere 0 1) : ‖g z‖ = 1 :=
    mem_sphere_zero_iff_norm.1 (hgs ▸ mem_image_of_mem g hz)
  have hC (z : ℂ) (hz : z ∈ annulus 1 R ∪ sphere 0 1) : g z ≠ 0 := by
    apply norm_pos_iff.1
    rcases hz with ha | hb
    · exact zero_lt_one.trans (hG z ha)
    · rw [hGB z hb]; exact zero_lt_one
  have hMap : MapsTo (fun z : ℂ => z⁻¹) {z : ℂ | R⁻¹ < ‖z‖ ∧ ‖z‖ ≤ 1}
      (annulus 1 R ∪ sphere 0 1) := by
    intro z hz
    rcases hz.2.lt_or_eq with h | h
    · exact Or.inl (hInv₁ ⟨hz.1, h⟩)
    · exact Or.inr (hInvS (mem_sphere_zero_iff_norm.2 h))
  have hPar : ∀ z : ℂ, R⁻¹ < ‖z‖ → z ≠ 0 := fun z hz => norm_pos_iff.1 (ha.trans hz)
  have hτd : DifferentiableOn ℂ τ (annulus R⁻¹ 1) := by
    have hgd := hf.congr hgf
    intro z hz
    exact ((hgd z⁻¹ (hInv₁ hz)).comp z
      (differentiableAt_id.inv (hPar z hz.1)).differentiableWithinAt hInv₁).inv
      (hC _ (Or.inl (hInv₁ hz)))
  have hIc : ContinuousOn (fun z : ℂ => z⁻¹) {z : ℂ | R⁻¹ < ‖z‖ ∧ ‖z‖ ≤ 1} :=
    continuousOn_id.inv₀ fun z hz => hPar z hz.1
  have hτc : ContinuousOn τ {z : ℂ | R⁻¹ < ‖z‖ ∧ ‖z‖ ≤ 1} :=
    (hgc.comp hIc hMap).inv₀ fun _ hz => hC _ (hMap hz)
  have hgi' : InjOn g (annulus 1 R ∪ sphere 0 1) := by
    intro x hx y hy he
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · apply hi hx hy
      rwa [hgf hx, hgf hy] at he
    · exact ((hG x hx).ne' (he ▸ hGB y hy)).elim
    · exact ((hG y hy).ne' (he.symm ▸ hGB x hx)).elim
    · exact hgi hx hy he
  have hτi : InjOn τ {z : ℂ | R⁻¹ < ‖z‖ ∧ ‖z‖ ≤ 1} := by
    intro z hz w hw he
    exact inv_injective (hgi' (hMap hz) (hMap hw) (inv_injective he))
  have hτ₀ (z : ℂ) (hz : R⁻¹ < ‖z‖) (hz₁ : ‖z‖ ≤ 1) : τ z ≠ 0 := inv_ne_zero (hC _ (hMap ⟨hz, hz₁⟩))
  have hτIn (z : ℂ) (hz : z ∈ annulus R⁻¹ 1) : ‖τ z‖ < 1 := by
    change ‖(g z⁻¹)⁻¹‖ < 1
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ (hG _ (hInv₁ hz))
  have hτBd (z : ℂ) (hz : ‖z‖ = 1) : ‖τ z‖ = 1 := by
    change ‖(g z⁻¹)⁻¹‖ = 1
    rw [norm_inv, hGB _ (hInvS (mem_sphere_zero_iff_norm.2 hz)), inv_one]
  obtain ⟨H, hHd, hHi, hHe, hH₀⟩ :=
    exists_reflected_inside_circle_collar ha ha₁ hτd hτc hτi hτ₀ hτIn hτBd
  rw [inv_inv] at hHd hHi hH₀
  let F (z : ℂ) := (H z⁻¹)⁻¹
  have hInv : MapsTo (fun z : ℂ => z⁻¹) (annulus R⁻¹ R) (annulus R⁻¹ R) := by
    intro z hz
    have hz₀ := ha.trans hz.1
    change R⁻¹ < ‖z⁻¹‖ ∧ ‖z⁻¹‖ < R
    rw [norm_inv]
    exact ⟨(inv_lt_inv₀ hR₀ hz₀).2 hz.2, inv_inv R ▸ (inv_lt_inv₀ hz₀ ha).2 hz.1⟩
  refine ⟨F, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact ((hHd z⁻¹ (hInv hz)).comp z
      (differentiableAt_id.inv (hPar z hz.1)).differentiableWithinAt hInv).inv (hH₀ _ (hInv hz))
  · intro z hz w hw he
    exact inv_injective (hHi (hInv hz) (hInv hw) (inv_injective he))
  · intro z hz
    change (H z⁻¹)⁻¹ = f z
    rw [hHe (hInv₂ hz).2.le]
    simpa [τ] using hgf hz
  · intro z hz
    exact inv_ne_zero (hH₀ _ (hInv hz))
  · have hEq : EqOn F g (sphere 0 1) := by
      intro z hz
      have hz' := mem_sphere_zero_iff_norm.1 (hInvS hz)
      change (H z⁻¹)⁻¹ = g z
      rw [hHe hz'.le]
      simp [τ]
    rw [hEq.image_eq, hgs]

end Thurston
