module

public import Thurston.Cylinder.TestingLoop
public import Thurston.Topology.SimpleLoopPower
public import Thurston.PartialMap.ClosedLift
public import TauCeti.Topology.Circle.Loop

@[expose] public section

/-! # Circle degree of a finite-period cylinder lift -/

open Set LiZhongQC Complex
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y]

/-- The horizontal loop at height `h` is simple, is in the core class, and has its usual
circumference parametrisation. -/
theorem FlatCylChart.exists_horizontalLoop {q : X → ℂ → ℂ} (D : FlatCylChart q)
    {h : ℝ} (hh : h ∈ Ioo 0 D.w) :
    ∃ γ : C(Circle, X), Function.Injective γ ∧ γ.Homotopic D.annulus.core ∧
      ∀ t : ℝ, γ (Circle.exp (2 * Real.pi * t)) = D.F ((D.ℓ : ℂ) * t + (h : ℂ) * I) := by
  let s := -(2 * Real.pi * h / D.ℓ)
  have hs : D.annulus.r₁ < Real.exp s ∧ Real.exp s < D.annulus.r₂ := by
    change Real.exp (-(2 * Real.pi * D.w / D.ℓ)) < Real.exp s ∧ Real.exp s < 1
    refine ⟨Real.exp_lt_exp.2 (neg_lt_neg (div_lt_div_of_pos_right ?_ D.hℓ)),
      Real.exp_lt_one_iff.2 (neg_lt_zero.mpr (div_pos (mul_pos Real.two_pi_pos hh.1) D.hℓ))⟩
    exact mul_lt_mul_of_pos_left hh.2 Real.two_pi_pos
  let γ := D.annulus.radialLoop (Real.exp s) hs
  refine ⟨γ, ?_, D.annulus.radialLoop_homotopic hs D.annulus.coreRadius_mem, fun t => ?_⟩
  · intro a b hab
    apply Subtype.ext
    have he : ((Real.exp s : ℝ) : ℂ) * (a : ℂ) = ((Real.exp s : ℝ) : ℂ) * (b : ℂ) :=
      D.annulus.inj (D.annulus.mem_dom_of_norm hs a) (D.annulus.mem_dom_of_norm hs b) hab
    exact mul_left_cancel₀ (by exact_mod_cast (Real.exp_pos s).ne') he
  · let z : ℂ := (s : ℂ) + ((2 * Real.pi * t : ℝ) : ℂ) * I
    have hzm : exp z ∈ D.annulus.dom := by
      have he : exp z = ((Real.exp s : ℝ) : ℂ) * (Circle.exp (2 * Real.pi * t) : ℂ) := by
        rw [Circle.coe_exp, ofReal_exp, ← exp_add]
      rw [he]
      exact D.annulus.mem_dom_of_norm hs _
    have he := (D.strip_of_log z hzm).2
    rw [D.annulus.radialLoop_circleExp s (2 * Real.pi * t) hs]
    change D.annulus.e (exp z) = _
    rw [← he]
    congr 1
    have hℓ : (D.ℓ : ℂ) ≠ 0 := by exact_mod_cast D.hℓ.ne'
    have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    dsimp [z, s]
    push_cast
    field_simp [Complex.I_ne_zero]
    linear_combination -(h : ℂ) * Complex.I_sq

/-- A finite-period lift of a flat cylinder maps its simple core onto a simple
downstairs core by the positive power map of its degree. -/
theorem exists_horizontalLoops_of_cylinder_lift {q : X → ℂ → ℂ} {r : Y → ℂ → ℂ}
    (D : FlatCylChart q) (E : FlatCylChart r) (d : ℕ) (hw : E.w = D.w) (hℓ : E.ℓ = d * D.ℓ)
    (G : Y → X) (hproj : ∀ z ∈ flatStrip E.w, G (E.F z) = D.F z) :
    ∃ (α : C(Circle, Y)) (β : C(Circle, X)), Function.Injective α ∧ Function.Injective β ∧
      α.Homotopic E.annulus.core ∧ β.Homotopic D.annulus.core ∧
      ∀ θ, G (α θ) = β (circlePower (d : ℤ) θ) := by
  let h := E.w / 2
  have hh : h ∈ Ioo 0 E.w := ⟨half_pos E.hw, half_lt_self E.hw⟩
  obtain ⟨α, hαi, hα, hαt⟩ := E.exists_horizontalLoop hh
  obtain ⟨β, hβi, hβ, hβt⟩ := D.exists_horizontalLoop (hw ▸ hh)
  refine ⟨α, β, hαi, hβi, hα, hβ, ?_⟩
  intro θ
  obtain ⟨t, rfl⟩ : ∃ t : ℝ, Circle.exp (2 * Real.pi * t) = θ :=
    ⟨Complex.arg θ / (2 * Real.pi), by rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]⟩
  have ht : (E.ℓ : ℂ) * t + (h : ℂ) * I ∈ flatStrip E.w := by
    change ((E.ℓ : ℂ) * t + (h : ℂ) * I).im ∈ Ioo 0 E.w
    simpa only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, zero_mul,
      zero_add, add_zero, mul_one] using hh
  rw [hαt, hproj _ ht, circlePower_exp, hβt]
  congr 1
  rw [hℓ]
  push_cast
  ring

/-- Circle degrees multiply when two parametrised closed lifts are composed. -/
theorem circlePower_comp (m n : ℤ) :
    (circlePower m).comp (circlePower n) = circlePower (n * m) := by
  apply ContinuousMap.ext
  intro z
  change (z ^ n) ^ m = z ^ (n * m)
  exact (zpow_mul z n m).symm

/-- The projection formula for two consecutive closed lifts. -/
theorem comp_projection_of_closed_core_lifts
    {Z : Type*} [TopologicalSpace Z] {G : Y → X} {H : Z → Y}
    {α : C(Circle, Z)} {β : C(Circle, Y)} {γ : C(Circle, X)} {d e : ℕ}
    (hα : ∀ θ, H (α θ) = β (circlePower (d : ℤ) θ))
    (hβ : ∀ θ, G (β θ) = γ (circlePower (e : ℤ) θ)) :
    ∀ θ, (G ∘ H) (α θ) = γ (circlePower ((d * e : ℕ) : ℤ) θ) := by
  intro θ
  rw [Function.comp_apply, hα, hβ]
  change γ (((circlePower (e : ℤ)).comp (circlePower (d : ℤ))) θ) = _
  rw [circlePower_comp, Nat.cast_mul]

open scoped unitInterval in
/-- The positive degree of a simple parametrised lift is the minimal monodromy period. -/
theorem closedLiftDegree_eq_of_simple_power
    {Z W : Type*} [TopologicalSpace Z] [TopologicalSpace W] {p : Z → W}
    (cov : IsCoveringMap p) {α : C(Circle, Z)} {β : C(Circle, W)} {d : ℕ} (hd : 0 < d)
    (hα : Function.Injective α) (hproj : ∀ θ, p (α θ) = β (circlePower (d : ℤ) θ)) :
    let path : Path (β 1) (β 1) :=
      ⟨β.comp TauCeti.unitToCircle, by simp, by simp⟩
    let e : p ⁻¹' {(β 1)} := ⟨α 1, by simpa [circlePower] using hproj 1⟩
    cov.closedLiftDegree (.of (.mk path)) e = d := by
  intro path e
  let γ : FundamentalGroup W (β 1) := .of (.mk path)
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  let z : ℝ → Circle := fun t => Circle.exp (2 * Real.pi * (t / (d : ℝ)))
  have hzπ (t : ℝ) : p (α (z t)) = β (Circle.exp (2 * Real.pi * t)) := by
    rw [hproj, show z t = Circle.exp (2 * Real.pi * (t / (d : ℝ))) from rfl, circlePower_exp]
    push_cast
    rw [div_mul_cancel₀ _ hd0]
  have hangle (n : ℕ) : Circle.exp (2 * Real.pi * (n : ℝ)) = 1 := by
    rw [mul_comm]
    simpa only [nsmul_eq_mul, zero_add, Circle.exp_zero] using (Circle.periodic_exp.nat_mul n) 0
  let E (n : ℕ) : p ⁻¹' {(β 1)} :=
    ⟨α (z n), by change p (α (z n)) = β 1; rw [hzπ, hangle]⟩
  have he₀ : E 0 = e := by
    apply Subtype.ext
    simp [E, e, z]
  have hz₀ : Continuous z := Circle.exp.continuous.comp ((continuous_id.div_const _).const_mul _)
  have hstep (n : ℕ) : cov.monodromyPerm (β 1) γ (E n) = E (n + 1) := by
    let F : C(I, Z) := ⟨fun u => α (z ((n : ℝ) + (u : ℝ))),
      α.continuous.comp (hz₀.comp (continuous_const.add continuous_subtype_val))⟩
    have hF : p ∘ F = path := by
      funext u
      change p (α (z ((n : ℝ) + (u : ℝ)))) = β (TauCeti.unitToCircle u)
      rw [hzπ, TauCeti.unitToCircle_apply]
      congr 1
      rw [add_comm (n : ℝ) (u : ℝ), mul_add, mul_comm (2 * Real.pi) (n : ℝ)]
      exact (Circle.periodic_exp.nat_mul n) _
    have hF₀ : F 0 = E n := by simp [F, E]
    apply Subtype.ext
    change (cov.monodromy (.mk path) (E n) : Z) = _
    rw [cov.monodromy_eq_apply_one hF hF₀]
    change α (z ((n : ℝ) + (1 : I))) = α (z (((n + 1 : ℕ) : ℝ)))
    push_cast
    rfl
  have hiter (n : ℕ) : (cov.monodromyPerm (β 1) γ)^[n] e = E n := by
    induction n with
    | zero => simpa using he₀.symm
    | succ n ih => rw [Function.iterate_succ_apply', ih, hstep]
  have hz1 (n : ℕ) : z n = 1 ↔ d ∣ n := by
    change Circle.exp (2 * Real.pi * ((n : ℝ) / (d : ℝ))) = 1 ↔ d ∣ n
    rw [← Circle.exp_zero, Circle.exp_eq_exp]
    constructor
    · rintro ⟨m, hm⟩
      have hm' : (n : ℝ) / (d : ℝ) = (m : ℝ) := by
        simp only [zero_add] at hm
        rw [mul_comm (m : ℝ)] at hm
        exact mul_left_cancel₀ Real.two_pi_pos.ne' hm
      have hn' : (n : ℝ) = (m : ℝ) * (d : ℝ) := (div_eq_iff hd0).1 hm'
      have hh : (d : ℤ) ∣ (n : ℤ) := ⟨m, by exact_mod_cast (hn'.trans (mul_comm _ _))⟩
      exact_mod_cast hh
    · rintro ⟨m, rfl⟩
      refine ⟨m, ?_⟩
      push_cast
      rw [zero_add, mul_comm (d : ℝ), mul_div_cancel_right₀ _ hd0, mul_comm]
  have hret (n : ℕ) : cov.monodromyPerm (β 1) (γ ^ n) e = e ↔ d ∣ n := by
    rw [cov.monodromyPerm_pow_apply, hiter]
    change E n = e ↔ d ∣ n
    have h : E n = e ↔ z n = 1 := by
      constructor
      · intro he
        exact hα (congrArg (fun y : p ⁻¹' {(β 1)} => (y : Z)) he)
      · intro he
        exact Subtype.ext (congrArg α he)
    rw [h, hz1]
  change cov.closedLiftDegree γ e = d
  exact Nat.dvd_antisymm
    ((cov.monodromy_pow_eq_self_iff γ d e).1 ((hret d).2 dvd_rfl))
    ((hret _).1 (cov.monodromy_pow_closedLiftDegree γ e))

end Thurston
