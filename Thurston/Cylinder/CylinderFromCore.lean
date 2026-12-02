module

public import Thurston.Cylinder.CoreDegree
public import Thurston.Cylinder.CylinderLift

@[expose] public section

/-! # A closed lift of a horizontal core extends to the full lifted cylinder -/

open Set Function Complex Topology LiZhongQC
open scoped unitInterval Manifold ContDiff

noncomputable section

namespace Thurston

variable {Y X : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
  [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

/-- A simple closed lift of a horizontal core extends across the full width with
the exact degree of the core. The returned chart contains the same parametrised loop. -/
theorem FlatCylChart.exists_closed_lift_of_horizontalCore {q : X → ℂ → ℂ}
    (D : FlatCylChart q) {G : Y → X} (hcov : IsCoveringMap G)
    (hG : ∀ y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G y)
    {h : ℝ} (hh : h ∈ Ioo 0 D.w) {α : C(Circle, Y)} {β : C(Circle, X)}
    {d : ℕ} (hd : 0 < d) (hα : Injective α)
    (hβ : ∀ t : ℝ, β (Circle.exp (2 * Real.pi * t)) = D.F ((D.ℓ : ℂ) * (t : ℂ) + (h : ℂ) * Complex.I))
    (hπ : ∀ θ, G (α θ) = β (circlePower (d : ℤ) θ)) :
    ∃ E : FlatCylChart (pbQD q G), E.w = D.w ∧ E.ℓ = d * D.ℓ ∧
      (∀ z ∈ flatStrip E.w, G (E.F z) = D.F z) ∧
      (∀ t : ℝ, α (Circle.exp (2 * Real.pi * t)) = E.F ((E.ℓ : ℂ) * (t : ℂ) + (h : ℂ) * Complex.I)) := by
  let v : ℝ → ℂ := fun t => (((d : ℝ) * D.ℓ : ℝ) : ℂ) * (t : ℂ) + (h : ℂ) * Complex.I
  have hv (t : ℝ) : v t ∈ flatStrip D.w := by
    change (v t).im ∈ Ioo 0 D.w
    simpa [v, Complex.add_im, Complex.mul_im] using hh
  have hcover (t : ℝ) : G (α (Circle.exp (2 * Real.pi * t))) = D.F (v t) := by
    rw [hπ, circlePower_exp, hβ]
    congr 1
    dsimp [v]
    push_cast
    ring
  obtain ⟨F, hF₀, hFc, hFG⟩ := exists_strip_lift_of_coveringOn hcov.isCoveringMapOn
    (fun z hz => (D.vert z hz).1.continuousWithinAt) (fun _ _ => mem_univ _)
    (hv 0) (by simpa using hcover 0)
  have hvc : Continuous v := by fun_prop
  have hFvc : Continuous (F ∘ v) :=
    (show ContinuousOn F (flatStrip D.w) from fun z hz => (hFc z hz).continuousWithinAt
      ).comp_continuous hvc hv
  have hαc : Continuous (fun t : ℝ => α (Circle.exp (2 * Real.pi * t))) :=
    α.continuous.comp (Circle.exp.continuous.comp (continuous_const.mul continuous_id))
  have heq := hcov.eq_of_comp_eq hFvc hαc
    (funext fun t => (hFG (v t) (hv t)).trans (hcover t).symm) 0 (by simpa using hF₀)
  have hFv (t : ℝ) : F (v t) = α (Circle.exp (2 * Real.pi * t)) := congrFun heq t
  have hclose : F (v 0 + (d : ℤ) * D.ℓ) = F (v 0) := by
    have h1 : v 0 + (d : ℤ) * D.ℓ = v 1 := by dsimp [v]; push_cast; ring
    rw [h1]
    exact (hFv 1).trans ((show α (Circle.exp (2 * Real.pi * 1)) =
      α (Circle.exp (2 * Real.pi * 0)) by simp).trans (hFv 0).symm)
  obtain ⟨e, E, he, hEF, hw, hℓ⟩ :=
    D.exists_closed_lift hcov hG hFc hFG (hv 0)
      (show (d : ℤ) ≠ 0 from by exact_mod_cast hd.ne') hclose
  have hproj (z : ℂ) (hz : z ∈ flatStrip E.w) : G (E.F z) = D.F z := by
    rw [hEF]
    exact hFG z (hw ▸ hz)
  obtain ⟨a, hai, -, ha⟩ := E.exists_horizontalLoop (hw.symm ▸ hh)
  have haπ (θ : Circle) : G (a θ) = β (circlePower (e : ℤ) θ) := by
    obtain ⟨t, rfl⟩ : ∃ t : ℝ, Circle.exp (2 * Real.pi * t) = θ :=
      ⟨Complex.arg θ / (2 * Real.pi), by rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]⟩
    rw [ha, hproj, circlePower_exp, hβ]
    · congr 1
      rw [hℓ]
      push_cast
      ring
    · change ((E.ℓ : ℂ) * (t : ℂ) + (h : ℂ) * Complex.I).im ∈ Ioo 0 E.w
      simpa [Complex.add_im, Complex.mul_im, hw] using hh
  have ha₁ : a 1 = α 1 := by
    have h1 := ha 0
    simp only [mul_zero, Circle.exp_zero, Complex.ofReal_zero, zero_add] at h1
    have h0 := hFv 0
    simpa [Function.comp_def, v, ← hEF, ← h1] using h0
  have hda := closedLiftDegree_eq_of_simple_power hcov he hai haπ
  have hdα := closedLiftDegree_eq_of_simple_power hcov hd hα hπ
  have hym : (⟨a 1, by simp [haπ, circlePower]⟩ : G ⁻¹' {β 1}) =
      ⟨α 1, by simp [hπ, circlePower]⟩ := Subtype.ext ha₁
  rw [hym] at hda
  have hed : e = d := hda.symm.trans hdα
  refine ⟨E, hw, by rwa [hed] at hℓ, hproj, fun t => ?_⟩
  rw [hEF, hℓ, hed, ← hFv t]

end Thurston

