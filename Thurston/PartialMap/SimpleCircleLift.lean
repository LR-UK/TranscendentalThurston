module

public import Thurston.PartialMap.ClosedLift
public import Thurston.Topology.SimpleLoopPower
public import TauCeti.Topology.MappingSpace.FreeLoop
public import Mathlib.Analysis.Convex.Contractible

@[expose] public section

/-! # Turning a finite monodromy orbit into an embedded lift -/

open Set Function Complex Topology
open scoped unitInterval

noncomputable section

namespace Thurston

variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E] {p : E → X}

/-- The based loop obtained by following a circle map once from its value at `1`. -/
def circleLoopClass (β : C(Circle, X)) : FundamentalGroup X (β 1) :=
  .fromPath (.mk ⟨β.comp TauCeti.unitToCircle, by simp, by simp⟩)

/-- A positive monodromy period is realised by an embedded closed lift of the
corresponding circle power, starting at the specified point of the fibre. -/
theorem exists_simple_closed_circle_lift (cov : IsCoveringMap p) {β : C(Circle, X)}
    (hβ : Injective β) (e : p ⁻¹' {β 1})
    (hd : 0 < cov.closedLiftDegree (circleLoopClass β) e) :
    ∃ α : C(Circle, E), Injective α ∧ α 1 = e ∧
      ∀ z, p (α z) = β (circlePower (cov.closedLiftDegree (circleLoopClass β) e : ℤ) z) := by
  let γ := circleLoopClass β
  let d := cov.closedLiftDegree γ e
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  let b : C(ℝ, X) := ⟨fun s => β (Circle.exp (2 * Real.pi * s)),
    β.continuous.comp (Circle.exp.continuous.comp (continuous_const.mul continuous_id))⟩
  have hshift (s : ℝ) (m : ℤ) : b (s + m) = b s := by
    change β (Circle.exp (2 * Real.pi * (s + m))) = β (Circle.exp (2 * Real.pi * s))
    rw [mul_add, mul_comm (2 * Real.pi) (m : ℝ), (Circle.periodic_exp.int_mul m) _]
  have : SimplyConnectedSpace ℝ := SimplyConnectedSpace.ofContractible ℝ
  have he : p e = b 0 := by simpa [b] using (show p e = β 1 from e.2)
  obtain ⟨F, ⟨hF₀, hF⟩, -⟩ := cov.existsUnique_continuousMap_lifts b (0 : ℝ) (e : E) he
  have hProj (s : ℝ) : p (F s) = b s := congrFun hF s
  let en (n : ℕ) : p ⁻¹' {β 1} := ⟨F n, by
    change p (F n) = β 1
    rw [hProj]
    simpa [b] using (hshift 0 (n : ℤ))⟩
  have hstep (n : ℕ) : cov.monodromyPerm (β 1) γ (en n) = en (n + 1) := by
    let L : C(I, E) := ⟨fun v => F ((v : ℝ) + n), by fun_prop⟩
    let base : Path (β 1) (β 1) := ⟨β.comp TauCeti.unitToCircle, by simp, by simp⟩
    have hL : p ∘ L = base := by
      funext v
      change p (F ((v : ℝ) + n)) = β (TauCeti.unitToCircle v)
      rw [hProj, ← Int.cast_natCast (R := ℝ), hshift]
      rw [TauCeti.unitToCircle_apply]
      rfl
    have hL₀ : L 0 = en n := by simp [L, en]
    apply Subtype.ext
    change (cov.monodromy (.mk base) (en n) : E) = _
    rw [cov.monodromy_eq_apply_one hL hL₀]
    simp [L, en, add_comm]
  have hit (n : ℕ) : cov.monodromyPerm (β 1) (γ ^ n) e = en n := by
    rw [cov.monodromyPerm_pow_apply]
    induction n with
    | zero => exact (Subtype.ext (by simpa [en] using hF₀)).symm
    | succ n ih => rw [Function.iterate_succ_apply', ih, hstep]
  have hret (n : ℕ) : F n = e ↔ d ∣ n := by
    rw [← cov.monodromy_pow_eq_self_iff γ n e, hit n]
    constructor
    · intro h
      exact Subtype.ext (show (en n : E) = e from h)
    · exact fun h => congrArg (fun v : p ⁻¹' {β 1} => (v : E)) h
  let L : C(I, E) := ⟨fun v => F ((d : ℝ) * (v : ℝ)), by fun_prop⟩
  have hL₀ : L 0 = e := by simpa [L] using hF₀
  have hL₁ : L 1 = e := by simpa [L] using (hret d).2 dvd_rfl
  let α := TauCeti.circleMapHomeomorphClosedUnitPath.symm ⟨L, hL₀.trans hL₁.symm⟩
  have hα (v : I) : α (TauCeti.unitToCircle v) = F ((d : ℝ) * (v : ℝ)) :=
    TauCeti.circleMapHomeomorphClosedUnitPath_symm_unitToCircle _ v
  have hα₁ : α 1 = e := by
    calc
      α 1 = α (TauCeti.unitToCircle 0) := congrArg α TauCeti.unitToCircle_zero.symm
      _ = F ((d : ℝ) * ((0 : I) : ℝ)) := hα 0
      _ = e := by simpa using hF₀
  refine ⟨α, ?_, hα₁, ?_⟩
  · intro z w heq
    obtain ⟨v, rfl⟩ := TauCeti.unitToCircle_surjective z
    obtain ⟨w, rfl⟩ := TauCeti.unitToCircle_surjective w
    rw [hα, hα] at heq
    wlog hvw : (v : ℝ) ≤ (w : ℝ) generalizing v w
    · exact (this w v heq.symm (le_of_not_ge hvw)).symm
    let a := (d : ℝ) * (v : ℝ)
    let c := (d : ℝ) * (w : ℝ)
    have hac : a ≤ c := mul_le_mul_of_nonneg_left hvw hdR.le
    have hbc : b c = b a := by rw [← hProj, ← hProj]; exact (congrArg p heq).symm
    have hexp : Circle.exp (2 * Real.pi * c) = Circle.exp (2 * Real.pi * a) := hβ hbc
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hexp
    have hcm : c = a + m := by
      apply mul_left_cancel₀ Real.two_pi_pos.ne'
      rw [hm, mul_add, mul_comm (2 * Real.pi) (m : ℝ)]
    have hm₀ : 0 ≤ m := by exact_mod_cast (show (0 : ℝ) ≤ m by linarith)
    have hline : (fun s : ℝ => F (s + a)) = fun s => F (s + c) := by
      refine cov.eq_of_comp_eq (by fun_prop) (by fun_prop) (funext fun s => ?_) 0 ?_
      · change p (F (s + a)) = p (F (s + c))
        rw [hProj, hProj, hcm, ← add_assoc, hshift]
      · simpa [a, c] using heq
    have hFclose : F m = e := by
      have h := congrFun hline (-a)
      rw [neg_add_cancel, hF₀, hcm, ← add_assoc, neg_add_cancel, zero_add] at h
      exact h.symm
    have hcast : (m.toNat : ℝ) = m := by exact_mod_cast (Int.toNat_of_nonneg hm₀)
    have hdiv : d ∣ m.toNat := (hret _).1 (by rw [hcast]; exact hFclose)
    obtain ⟨n, hn⟩ := hdiv
    have hmR : (m : ℝ) = (d : ℝ) * (n : ℝ) := by
      rw [← Int.toNat_of_nonneg hm₀, Int.cast_natCast, hn, Nat.cast_mul]
    have hwv : (w : ℝ) = (v : ℝ) + n := by
      apply mul_left_cancel₀ hdR.ne'
      simpa only [a, c, hmR, mul_add] using hcm
    rw [TauCeti.unitToCircle_apply, TauCeti.unitToCircle_apply, hwv, mul_add,
      mul_comm (2 * Real.pi) (n : ℝ), (Circle.periodic_exp.nat_mul n) _]
  · intro z
    obtain ⟨v, rfl⟩ := TauCeti.unitToCircle_surjective z
    rw [hα, hProj, TauCeti.unitToCircle_apply, circlePower_exp]
    dsimp [b, d, γ]
    push_cast
    ring_nf

end Thurston

