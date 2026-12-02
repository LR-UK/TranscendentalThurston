module

public import Thurston.Foliation.Basic

@[expose] public section

/-! # Intersections of radial loops in two annuli -/

open Set Metric

namespace Thurston.ConfAnnulus

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- For each pair of interior log radii, the number of points in the
corresponding fibre of the two radial coordinates is bounded below by
the geometric intersection number of the two cores. -/
theorem loopInt_le_logRadius_fiber (A B : ConfAnnulus X)
    (U : Set ℂ) (g : ℂ → ℂ)
    (hg : MapsTo g U B.dom)
    (he : ∀ z ∈ U, B.e (g z) = A.e z)
    (hcover : ∀ z ∈ A.dom, A.e z ∈ B.e '' B.dom → z ∈ U)
    (p : ℝ × ℝ)
    (hp : p ∈ Ioo (Real.log A.r₁) (Real.log A.r₂) ×ˢ Ioo (Real.log B.r₁) (Real.log B.r₂)) :
    loopInt A.core B.core ≤
      (U ∩ (fun z => (Real.log ‖z‖, Real.log ‖g z‖)) ⁻¹' {p}).encard := by
  let a := Real.exp p.1
  let b := Real.exp p.2
  have ha : A.r₁ < a ∧ a < A.r₂ := by
    simpa only [a, Real.exp_log A.pos, Real.exp_log (A.pos.trans A.lt)] using
      And.intro (Real.exp_lt_exp.2 hp.1.1) (Real.exp_lt_exp.2 hp.1.2)
  have hb : B.r₁ < b ∧ b < B.r₂ := by
    simpa only [b, Real.exp_log B.pos, Real.exp_log (B.pos.trans B.lt)] using
      And.intro (Real.exp_lt_exp.2 hp.2.1) (Real.exp_lt_exp.2 hp.2.2)
  let α := A.radialLoop a ha
  let β := B.radialLoop b hb
  let I : Set (Circle × Circle) := {q | α q.1 = β q.2}
  have hI : loopInt A.core B.core ≤ I.encard := by
    apply iInf_le_of_le α
    apply iInf_le_of_le (Or.inl (A.radialLoop_homotopic ha A.coreRadius_mem) : α ∈ loopClass A.core)
    apply iInf_le_of_le β
    exact iInf_le _ (Or.inl (B.radialLoop_homotopic hb B.coreRadius_mem) : β ∈ loopClass B.core)
  refine hI.trans (Set.encard_le_encard_of_injOn (f := fun q : Circle × Circle => (a : ℂ) * q.1) ?_ ?_)
  · intro q hq
    let z := (a : ℂ) * (q.1 : ℂ)
    let w := (b : ℂ) * (q.2 : ℂ)
    have hz : z ∈ A.dom := A.mem_dom_of_norm ha q.1
    have hw : w ∈ B.dom := B.mem_dom_of_norm hb q.2
    have hzw : A.e z = B.e w := hq
    have hu : z ∈ U := hcover z hz ⟨w, hw, hzw.symm⟩
    have hgw : g z = w := B.inj (hg hu) hw ((he z hu).trans hzw)
    have hz' : ‖z‖ = a := by simp [z, Circle.norm_coe, a]
    have hw' : ‖w‖ = b := by simp [w, Circle.norm_coe, b]
    refine ⟨hu, mem_singleton_iff.2 (Prod.ext ?_ ?_)⟩
    · change Real.log ‖z‖ = _
      rw [hz', Real.log_exp]
    · change Real.log ‖g z‖ = _
      rw [hgw, hw', Real.log_exp]
  · intro q hq q' hq' heq
    have ha₀ : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
    have hb₀ : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
    have hqa : q.1 = q'.1 := Subtype.ext (mul_left_cancel₀ ha₀ heq)
    have hr : β q.2 = β q'.2 := hq.symm.trans ((congrArg α hqa).trans hq')
    have hr' := B.inj (B.mem_dom_of_norm hb q.2) (B.mem_dom_of_norm hb q'.2) hr
    exact Prod.ext hqa (Subtype.ext (mul_left_cancel₀ hb₀ hr'))

end Thurston.ConfAnnulus
