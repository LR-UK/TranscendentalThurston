module

public import Thurston.Levy.RoundCapArgumentPrinciple
public import Mathlib.Analysis.Meromorphic.NormalForm

@[expose] public section

/-! # The normalized meromorphic coefficient on a round boundary -/

open Set Metric Topology Function Filter

noncomputable section

namespace Thurston

/-- On a round boundary avoiding the divisor, take the normalized
coefficient and evaluate it on the positive tangent. Their windings
are the order sum and that sum plus two, respectively. -/
theorem exists_normalized_round_boundary_windings
    {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hf : MeromorphicOn f U)
    {r : ℝ} (hr : 0 < r) (hD : closedBall 0 r ⊆ U)
    (P : Finset ℂ) (m : ℂ → ℤ)
    (hP : ∀ w ∈ P, w ∈ ball 0 r)
    (hoff : ∀ w ∈ U, w ∉ P → meromorphicOrderAt f w = 0)
    (hO : ∀ w ∈ P, meromorphicOrderAt f w = (m w : WithTop ℤ)) :
    ∃ u v : C(Circle, {z : ℂ // z ≠ 0}),
      nonzeroLoopDegree u = ∑ w ∈ P, m w ∧
      nonzeroLoopDegree v = 2 + ∑ w ∈ P, m w ∧
      (∀ t : Circle, (u t : ℂ) = toMeromorphicNFOn f U ((r : ℂ) * (t : ℂ))) ∧
      ∀ t : Circle, (v t : ℂ) = (u t : ℂ) * (Complex.I * (r : ℂ) * (t : ℂ)) ^ 2 := by
  let F := toMeromorphicNFOn f U
  have hNF : MeromorphicNFOn F U := meromorphicNFOn_toMeromorphicNFOn f U
  have hMer (w : ℂ) (hw : w ∈ U) : MeromorphicAt F w := (hNF hw).meromorphicAt
  have hOrder (w : ℂ) (hw : w ∈ U) : meromorphicOrderAt F w = meromorphicOrderAt f w :=
    meromorphicOrderAt_congr (hf.toMeromorphicNFOn_eq_self_on_nhdsNE hw)
  have hOff (w : ℂ) (hw : w ∈ U) (hWP : w ∉ P) : AnalyticAt ℂ F w ∧ F w ≠ 0 := by
    have h0 : meromorphicOrderAt F w = 0 := (hOrder w hw).trans (hoff w hw hWP)
    exact ⟨(hNF hw).meromorphicOrderAt_nonneg_iff_analyticAt.1 h0.ge,
      (hNF hw).meromorphicOrderAt_eq_zero_iff.1 h0⟩
  let c (t : Circle) := (r : ℂ) * (t : ℂ)
  have hc : Continuous c := continuous_const.mul continuous_subtype_val
  have hRad (t : Circle) : ‖c t‖ = r := by
    simp [c, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have hcU : ∀ t, c t ∈ U := fun t => hD (mem_closedBall_zero_iff.2 (hRad t).le)
  have hcP : ∀ t, c t ∉ P := fun t ht => by
    have hlt := mem_ball_zero_iff.1 (hP _ ht)
    linarith [hRad t]
  have hFc : ContinuousOn F (U \ (P : Set ℂ)) :=
    fun z hz => (hOff z hz.1 hz.2).1.continuousAt.continuousWithinAt
  have hLoop : Continuous (F ∘ c) :=
    continuousOn_univ.1 (hFc.comp hc.continuousOn fun t _ => ⟨hcU t, hcP t⟩)
  let u : C(Circle, {z : ℂ // z ≠ 0}) :=
    ⟨fun t => ⟨F (c t), (hOff (c t) (hcU t) (hcP t)).2⟩, hLoop.subtype_mk _⟩
  let T (t : Circle) := Complex.I * (r : ℂ) * (t : ℂ)
  have hT : Continuous T := continuous_const.mul continuous_subtype_val
  have hT₀ (t : Circle) : T t ≠ 0 := mul_ne_zero
    (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hr.ne')) (Circle.coe_ne_zero t)
  let v : C(Circle, {z : ℂ // z ≠ 0}) :=
    ⟨fun t => ⟨(u t : ℂ) * T t ^ 2, mul_ne_zero (u t).2 (pow_ne_zero _ (hT₀ t))⟩,
      (((continuous_subtype_val.comp u.continuous).mul (hT.pow 2))).subtype_mk _⟩
  have hu (t : Circle) : (u t : ℂ) = F (0 + (r : ℂ) * (t : ℂ)) := by
    change F (c t) = _
    simp [c]
  have hPm (w : ℂ) (hw : w ∈ P) : MeromorphicAt F w :=
    hMer w (hD (ball_subset_closedBall (hP w hw)))
  have hPo (w : ℂ) (hw : w ∈ P) : meromorphicOrderAt F w = (m w : WithTop ℤ) :=
    (hOrder w (hD (ball_subset_closedBall (hP w hw)))).trans (hO w hw)
  refine ⟨u, v, nonzeroLoopDegree_eq_sum_orders_of_round_boundary hU hr hD P m
    hP hOff hPm hPo u hu, ?_, fun _ => rfl, fun _ => rfl⟩
  exact nonzeroLoopDegree_evaluation_eq_two_add_sum_orders_of_round_boundary
    hU hr hD P m hP hOff hPm hPo u v hu (fun _ => rfl)

end Thurston
