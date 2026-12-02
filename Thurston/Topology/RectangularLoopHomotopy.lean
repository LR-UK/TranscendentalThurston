module

public import TauCeti.Topology.MappingSpace.FreeLoop
public import Mathlib.Topology.Homotopy.Path
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.Deriv.CompMul

@[expose] public section

/-! # Rescaling the parameter of a loop homotopy -/

open Set Function Topology TauCeti MeasureTheory
open scoped unitInterval Interval

namespace Thurston

variable {X : Type*} [TopologicalSpace X]

/-- A homotopy on a rectangle with fixed coincident endpoints
gives homotopic circle maps by an affine parametrisation. -/
theorem exists_circleHomotopy_of_fixed_rectangle {a b : ℝ} (hab : a ≤ b)
    {H : ℝ × ℝ → X} (hH : ContinuousOn H (Icc 0 1 ×ˢ Icc a b)) (x : X)
    (hEnds : ∀ t ∈ Icc (0 : ℝ) 1, H (t, a) = x ∧ H (t, b) = x) :
    ∃ α β : C(Circle, X), α.Homotopic β ∧
      ∀ u : I,
        α (Circle.exp (2 * Real.pi * u)) = H (0, (b - a) * (u : ℝ) + a) ∧
        β (Circle.exp (2 * Real.pi * u)) = H (1, (b - a) * (u : ℝ) + a) := by
  let g (u : ℝ) := (b - a) * u + a
  have hg : MapsTo g (Icc 0 1) (Icc a b) := by
    intro u hu
    exact ⟨le_add_of_nonneg_left (mul_nonneg (sub_nonneg.2 hab) hu.1), by
      calc
        g u ≤ (b - a) * 1 + a :=
          add_le_add_left (mul_le_mul_of_nonneg_left hu.2 (sub_nonneg.2 hab)) _
        _ = b := by ring⟩
  have hg₀ : g 0 = a := by simp [g]
  have hg₁ : g 1 = b := by simp [g]
  let K (p : I × I) := H ((p.1 : ℝ), g (p.2 : ℝ))
  have hK : Continuous K := by
    have hComp : Continuous (fun p : I × I => ((p.1 : ℝ), g (p.2 : ℝ))) :=
      (continuous_subtype_val.comp continuous_fst).prodMk (by dsimp [g]; fun_prop)
    apply continuousOn_univ.1
    exact hH.comp hComp.continuousOn (fun p _ => ⟨p.1.property, hg p.2.property⟩)
  let P (t : I) : Path x x :=
    ⟨⟨fun u => K (t, u), hK.comp (continuous_const.prodMk continuous_id)⟩,
      (by simpa only [K, Set.Icc.coe_zero, hg₀] using (hEnds t t.property).1),
      (by simpa only [K, Set.Icc.coe_one, hg₁] using (hEnds t t.property).2)⟩
  have hRel : (P 0).Homotopic (P 1) := by
    refine ⟨⟨⟨⟨K, hK⟩, fun _ => rfl, fun _ => rfl⟩, ?_⟩⟩
    intro t u hu
    rcases hu with hu | hu
    · change u = 0 at hu
      subst u
      exact (P t).source.trans (P 0).source.symm
    · change u ∈ ({1} : Set I) at hu
      have h : u = 1 := hu
      subst u
      exact (P t).target.trans (P 0).target.symm
  obtain ⟨L⟩ := hRel
  obtain ⟨k⟩ := (Path.joined_toCircle_iff_homotopicWith (P 0) (P 1)).2
    ⟨⟨L.toHomotopy, fun t => (L.source t).trans (L.target t).symm⟩⟩
  have hk : Continuous (fun p : I × Circle => k p.1 p.2) := by fun_prop
  refine ⟨(P 0).toCircle, (P 1).toCircle,
    ⟨⟨⟨_, hk⟩, fun t => congrArg (fun f : C(Circle, X) => f t) k.source,
      fun t => congrArg (fun f : C(Circle, X) => f t) k.target⟩⟩, ?_⟩
  intro u
  simp only [Path.toCircle_exp]
  exact ⟨rfl, rfl⟩

/-- A positive affine change of parameter preserves the integral of an
absolute real or imaginary part of a square root times the velocity. -/
theorem integral_abs_component_reparam
    (R : ℂ →L[ℝ] ℝ) (p B : ℝ → ℂ) {c : ℝ} (hc : 0 < c) (d a b : ℝ) :
    (∫ u in a..b, |R (B (c * u + d) * deriv (fun v => p (c * v + d)) u)|) =
      ∫ u in (c * a + d)..(c * b + d), |R (B u * deriv p u)| := by
  have hd (u : ℝ) : deriv (fun v => p (c * v + d)) u = c • deriv p (c * u + d) := by
    rw [show (fun v => p (c * v + d)) = (fun w => p (w + d)) ∘ (fun v => c * v) from rfl]
    exact (deriv_comp_mul_left c (fun w => p (w + d)) u).trans
      (congrArg (c • ·) (deriv_comp_add_const p d (c * u)))
  simp_rw [hd, mul_smul_comm, map_smul, smul_eq_mul, abs_mul, abs_of_pos hc]
  let f (u : ℝ) := |R (B u * deriv p u)|
  rw [intervalIntegral.integral_const_mul]
  change c * (∫ u in a..b, f (c * u + d)) = ∫ u in (c * a + d)..(c * b + d), f u
  rw [intervalIntegral.integral_comp_mul_add f hc.ne',
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]

end Thurston