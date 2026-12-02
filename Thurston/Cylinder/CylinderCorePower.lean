module

public import Thurston.Cylinder.CylinderData
public import Thurston.Topology.CoreLift
public import Thurston.Topology.SimpleLoopPower
public import TauCeti.Topology.MappingSpace.FreeLoop

@[expose] public section

/-! # A loop in an annulus represents a power of its core class -/

open Set Complex Topology LiZhongQC
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Thurston

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]

/-- A loop in an embedded annulus is freely homotopic to an integer power of its core. -/
theorem ConfAnnulus.exists_homotopic_core_power (E : ConfAnnulus Y) (γ : C(Circle, Y))
    (hγ : ∀ t, γ t ∈ E.image) :
    ∃ m : ℤ, γ.Homotopic (E.core.comp (circlePower m)) := by
  let g := Function.invFunOn E.e E.dom
  have he : ContinuousOn E.e E.dom := fun z hz => (E.holo z hz).continuousAt.continuousWithinAt
  have hgc : ContinuousOn g E.image :=
    continuousOn_invFunOn_of_injOn (isOpen_annulus _ _) he E.inj
  let c : C(Circle, ℂ) := ⟨g ∘ γ, hgc.comp_continuous γ.continuous hγ⟩
  have hc (t : Circle) : c t ∈ E.dom := Function.invFunOn_mem (hγ t)
  have hcg (t : Circle) : E.e (c t) = γ t := Function.invFunOn_eq (hγ t)
  obtain ⟨L, hLc, hL, m, hper⟩ := exists_log_lift c
    (fun t => norm_pos_iff.mp (E.pos.trans (hc t).1))
  let a := Real.log E.coreRadius
  let b : ℂ := 2 * Real.pi * Complex.I * m
  let B : ℝ → ℂ := fun t => (a : ℂ) + (t : ℂ) * b
  have ha (t : ℝ) : (B t).re = a := by
    simp [B, b, Complex.mul_re, Complex.mul_im]
  have hR : 0 < E.coreRadius := E.pos.trans E.coreRadius_mem.1
  have hlogBounds {z : ℂ} (hz : exp z ∈ E.dom) :
      z.re ∈ Ioo (Real.log E.r₁) (Real.log E.r₂) := by
    change E.r₁ < ‖exp z‖ ∧ ‖exp z‖ < E.r₂ at hz
    rw [norm_exp] at hz
    exact ⟨(Real.log_lt_iff_lt_exp E.pos).2 hz.1,
      (Real.lt_log_iff_exp_lt (E.pos.trans E.lt)).2 hz.2⟩
  have hLl (t : ℝ) : (L t).re ∈ Ioo (Real.log E.r₁) (Real.log E.r₂) :=
    hlogBounds (hL t ▸ hc (Circle.exp (2 * Real.pi * t)))
  have hal : a ∈ Ioo (Real.log E.r₁) (Real.log E.r₂) :=
    ⟨Real.log_lt_log E.pos E.coreRadius_mem.1, Real.log_lt_log hR E.coreRadius_mem.2⟩
  let z : I × I → ℂ := fun p => (1 - (p.1 : ℝ)) • L p.2 + (p.1 : ℝ) • B p.2
  have hBc : Continuous B := continuous_const.add (continuous_ofReal.mul_const b)
  have hzc : Continuous z :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (hLc.comp (continuous_subtype_val.comp continuous_snd))).add
      ((continuous_subtype_val.comp continuous_fst).smul (hBc.comp (continuous_subtype_val.comp continuous_snd)))
  have hz (p : I × I) : exp (z p) ∈ E.dom := by
    have hr : (z p).re ∈ Ioo (Real.log E.r₁) (Real.log E.r₂) := by
      change ((1 - (p.1 : ℝ)) • L p.2 + (p.1 : ℝ) • B p.2).re ∈ _
      rw [add_re, smul_re, smul_re, ha]
      exact convex_Ioo _ _ (hLl p.2) hal (sub_nonneg.2 p.1.2.2) p.1.2.1 (by ring)
    change E.r₁ < ‖exp (z p)‖ ∧ ‖exp (z p)‖ < E.r₂
    rw [norm_exp]
    exact ⟨(Real.log_lt_iff_lt_exp E.pos).1 hr.1,
      (Real.lt_log_iff_exp_lt (E.pos.trans E.lt)).1 hr.2⟩
  let H : C(I × I, Y) := ⟨fun p => E.e (exp (z p)),
    he.comp_continuous (continuous_exp.comp hzc) hz⟩
  have hzper (u : I) : z (u, 1) = z (u, 0) + b := by
    have hl : L 1 = L 0 + b := by simpa [b] using hper 0
    have hb : B 1 = B 0 + b := by simp [B]
    have hcoeff : (1 - (u : ℝ)) • b + (u : ℝ) • b = b := by
      rw [← add_smul, sub_add_cancel, one_smul]
    simp only [z, Set.Icc.coe_one, Set.Icc.coe_zero, hl, hb, smul_add]
    rw [show (1 - (u : ℝ)) • L 0 + (1 - (u : ℝ)) • b + ((u : ℝ) • B 0 + (u : ℝ) • b) =
      (1 - (u : ℝ)) • L 0 + (u : ℝ) • B 0 + ((1 - (u : ℝ)) • b + (u : ℝ) • b) by abel, hcoeff]
  have hclosed (u : I) : H (u, 0) = H (u, 1) := by
    change E.e (exp (z (u, 0))) = E.e (exp (z (u, 1)))
    have hb : exp b = 1 := by
      change exp ((2 * Real.pi * Complex.I) * (m : ℂ)) = 1
      rw [mul_comm (2 * Real.pi * Complex.I) (m : ℂ), exp_int_mul, exp_two_pi_mul_I, one_zpow]
    rw [hzper, exp_add (z (u, 0)) b, hb, mul_one]
  let Hp : C(I, C(I, Y)) :=
    ⟨fun u => ⟨fun t => H (u, t), H.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      ContinuousMap.continuous_of_continuous_uncurry _ H.continuous⟩
  let P : C(I, TauCeti.ClosedUnitPath Y) :=
    ⟨fun u => ⟨Hp u, hclosed u⟩, Hp.continuous.subtype_mk _⟩
  let e := TauCeti.circleMapHomeomorphClosedUnitPath (Q := Y)
  have h0 : P 0 = e γ := by
    apply Subtype.ext
    ext t
    rw [TauCeti.circleMapHomeomorphClosedUnitPath_apply, TauCeti.unitToCircle_apply]
    change E.e (exp (z (0, t))) = _
    have heq : z (0, t) = L t := by simp [z]
    rw [heq, ← hL, hcg]
  have h1 : P 1 = e (E.core.comp (circlePower m)) := by
    apply Subtype.ext
    ext t
    rw [TauCeti.circleMapHomeomorphClosedUnitPath_apply, TauCeti.unitToCircle_apply,
      ContinuousMap.comp_apply, circlePower_exp]
    change E.e (exp (z (1, t))) = E.e ((E.coreRadius : ℂ) *
      (Circle.exp (2 * Real.pi * ((t : ℝ) * m)) : ℂ))
    have heq : z (1, t) = B t := by simp [z]
    rw [heq]
    simp only [B, exp_add, a, ← ofReal_exp, Real.exp_log hR, Circle.coe_exp]
    congr 2
    push_cast
    simp only [b]
    ring
  let K : C(I, C(Circle, Y)) :=
    (⟨e.symm, e.symm.continuous⟩ : C(TauCeti.ClosedUnitPath Y, C(Circle, Y))).comp P
  refine ⟨m, ⟨⟨⟨fun p => K p.1 p.2, by fun_prop⟩, ?_, ?_⟩⟩⟩
  · intro t
    change e.symm (P 0) t = γ t
    rw [h0, Homeomorph.symm_apply_apply]
  · intro t
    change e.symm (P 1) t = (E.core.comp (circlePower m)) t
    rw [h1, Homeomorph.symm_apply_apply]

/-- An annulus containing a loop in an essential nonperipheral simple class has that core class. -/
theorem ConfAnnulus.hasCore_of_loop_inside {A : Finset Y} [T2Space Y] [CompactSpace Y]
    {π : ℂ → Y} (hπ : MS.IsHoloDiscCover (A : Set Y) π)
    (E : ConfAnnulus (puncturedOpens A)) (α γ : C(Circle, puncturedOpens A))
    (hαs : Function.Injective α) (hαe : IsEssentialLoop α) (hαp : ¬ IsPeripheralLoop A α)
    (hγ : ∀ t, γ t ∈ E.image) (hγα : γ.Homotopic α) :
    E.HasCore α := by
  obtain ⟨m, hpow⟩ := E.exists_homotopic_core_power γ hγ
  rcases (hπ.homotopic_core_of_simple_of_homotopic_power A.finite_toSet α E.core hαs hαe hαp
    (hγα.symm.trans hpow)).2 with h | h
  · exact Or.inl h.symm
  · have he : reverseLoop (reverseLoop E.core) = E.core := reverseLoop_reverseLoop E.core
    exact Or.inr ((congrArg (fun c => c.Homotopic (reverseLoop α)) he).mp (homotopic_reverseLoop h).symm)

end Thurston
