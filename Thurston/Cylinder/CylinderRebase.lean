module

public import Thurston.Cylinder.CylinderFromCore
public import Thurston.Cylinder.CylinderWinding
public import Thurston.Cylinder.ClosedLiftImages
public import Thurston.PartialMap.CirclePowerPath

@[expose] public section

/-! # A finite cylinder lift can be based on any chart of its downstairs image -/

open Set Function Complex Topology LiZhongQC
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Thurston

variable {Y X : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
  [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

/-- A finite lift of one chart can be written as a finite lift of another chart with
the same downstairs image. In particular a choice of downstairs maximal chart
does not change which lifted images are counted. -/
theorem exists_rebased_closed_cylinder_lift {q : X → ℂ → ℂ}
    (D E : FlatCylChart q) {G : Y → X} (hcov : IsCoveringMap G)
    (hG : ∀ y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G y)
    (Et : FlatCylChart (pbQD q G)) {d : ℕ} (hd : 0 < d)
    (hw : Et.w = E.w) (hℓ : Et.ℓ = d * E.ℓ)
    (hπ : ∀ z ∈ flatStrip Et.w, G (Et.F z) = E.F z)
    (hDE : D.F '' flatStrip D.w = E.F '' flatStrip E.w)
    {h : ℝ} (hh : h ∈ Ioo 0 D.w) {β : C(Circle, X)}
    (hβi : Injective β) (hβess : IsEssentialLoop β)
    (hβ : ∀ t : ℝ, β (Circle.exp (2 * Real.pi * t)) =
      D.F ((D.ℓ : ℂ) * (t : ℂ) + (h : ℂ) * Complex.I)) :
    ∃ (Dt : FlatCylChart (pbQD q G)) (j : ℕ), 0 < j ∧
      Dt.w = D.w ∧ Dt.ℓ = j * D.ℓ ∧ (∀ z ∈ flatStrip Dt.w, G (Dt.F z) = D.F z) ∧
      Dt.F '' flatStrip Dt.w = Et.F '' flatStrip Et.w := by
  let a : C(ℝ, X) := β.comp ⟨Circle.exp, Circle.exp.continuous⟩
  have ha (t : ℝ) : a t ∈ E.F '' flatStrip E.w := by
    rw [← hDE]
    have hT : Circle.exp (2 * Real.pi * (t / (2 * Real.pi))) = Circle.exp t := by
      rw [mul_comm, div_mul_cancel₀ _ Real.two_pi_pos.ne']
    change β (Circle.exp t) ∈ _
    rw [← hT, hβ]
    refine ⟨_, ?_, rfl⟩
    change ((D.ℓ : ℂ) * ((t / (2 * Real.pi) : ℝ) : ℂ) + (h : ℂ) * Complex.I).im ∈ Ioo 0 D.w
    simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, zero_add, add_zero]
    exact hh
  obtain ⟨v, hv, hEv⟩ := E.exists_strip_lift_real a ha
  obtain ⟨m, -, hm⟩ := E.exists_winding β hβess v.continuous (fun t => ⟨hv t, hEv t⟩)
  have hr (n : ℕ) : v (2 * Real.pi * n) = v 0 + (n : ℂ) * (m : ℂ) * (E.ℓ : ℂ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, mul_add, mul_one, hm, ih, Nat.cast_succ]
      ring
  have hret : Et.F (v (2 * Real.pi * d)) = Et.F (v 0) := by
    rw [hr d, show (d : ℂ) * (m : ℂ) * (E.ℓ : ℂ) = (m : ℂ) * (Et.ℓ : ℂ) by
      rw [hℓ]; push_cast; ring]
    exact periodic_int_of_strip Et.per m _ (hw.symm ▸ hv 0)
  let P := circleTurnsPath β d
  let V : I → ℂ := fun t => v (2 * Real.pi * ((t : ℝ) * (d : ℝ)))
  have hVc : Continuous V := v.continuous.comp (by fun_prop)
  have hEc : ContinuousOn Et.F (flatStrip Et.w) := fun z hz => (Et.vert z hz).1.continuousWithinAt
  let F : C(I, Y) := ⟨Et.F ∘ V, hEc.comp_continuous hVc (fun t => hw.symm ▸ hv _)⟩
  have hFP : G ∘ F = P := by
    funext t
    change G (Et.F (V t)) = P t
    rw [hπ _ (hw.symm ▸ hv _), hEv, circleTurnsPath_apply, TauCeti.unitToCircle_apply, circlePower_exp]
    rfl
  let p₀ := Et.F (v 0)
  have hp₀ : G p₀ = β 1 := by
    dsimp [p₀]
    rw [hπ _ (hw.symm ▸ hv _), hEv]
    simp [a]
  let e : G ⁻¹' {β 1} := ⟨p₀, hp₀⟩
  have hF₀ : F 0 = (e : Y) := by simp [F, V, e, p₀]
  have hF₁ : F 1 = (e : Y) := by simpa [F, V, e, p₀] using hret
  have hclosed : hcov.monodromyPerm (β 1) (circleLoopClass β ^ d) e = e := by
    apply Subtype.ext
    change (hcov.monodromy (circleLoopClass β ^ d).toPath e : Y) = e
    rw [circleLoopClass_pow_eq]
    exact (hcov.monodromy_eq_apply_one hFP hF₀).trans hF₁
  let j := hcov.closedLiftDegree (circleLoopClass β) e
  have hj : 0 < j := Nat.pos_of_dvd_of_pos ((hcov.monodromy_pow_eq_self_iff _ _ _).1 hclosed) hd
  obtain ⟨α, hαi, hα₁, hαπ⟩ := exists_simple_closed_circle_lift hcov hβi e hj
  obtain ⟨Dt, hwD, hℓD, hπD, hα⟩ := D.exists_closed_lift_of_horizontalCore
    hcov hG hh hj hαi hβ hαπ
  have hD₀ : Dt.F ((h : ℂ) * Complex.I) = p₀ := by
    have he := hα 0
    simpa [hα₁, e] using he.symm
  have hcover : IsCoveringMap (fun y : (univ : Set Y) => G y) :=
    hcov.comp_homeomorph (Homeomorph.Set.univ Y)
  have hDtC : ContinuousOn Dt.F (flatStrip D.w) := fun z hz =>
    (Dt.vert z (hwD.symm ▸ hz)).1.continuousWithinAt
  have hEtC : ContinuousOn Et.F (flatStrip E.w) := fun z hz =>
    (Et.vert z (hw.symm ▸ hz)).1.continuousWithinAt
  have hh' : (h : ℂ) * Complex.I ∈ flatStrip D.w := by
    change ((h : ℂ) * Complex.I).im ∈ Ioo 0 D.w
    simpa [Complex.mul_im] using hh
  refine ⟨Dt, j, hj, hwD, hℓD, hπD, ?_⟩
  rw [hwD, hw]
  exact image_eq_of_overlapping_strip_lifts hcover D E hDtC hEtC
    (mapsTo_univ _ _) (mapsTo_univ _ _) (fun _ hz => hπD _ (hwD.symm ▸ hz)) (fun _ hz => hπ _ (hw.symm ▸ hz))
    hDE ⟨p₀, ⟨_, hh', hD₀⟩, ⟨v 0, hv 0, rfl⟩⟩

end Thurston

