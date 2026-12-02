module

public import LiZhongExternal.Topology.InvarianceOfDomain

@[expose] public section

/-! # Invariance of dimension for open subsets of finite real powers -/

open Set Function Topology
noncomputable section

namespace Thurston

/-- A nonempty open region in a finite real power cannot inject
continuously into a smaller real power. -/
theorem dimension_le_of_continuous_injOn_open {m n : ℕ}
    {U : Set (Fin m → ℝ)} (hU : IsOpen U) (hUn : U.Nonempty)
    {f : (Fin m → ℝ) → (Fin n → ℝ)} (hf : ContinuousOn f U) (hi : InjOn f U) :
    m ≤ n := by
  classical
  by_contra! h
  let j : Fin m := ⟨n, h⟩
  let e (x : Fin n → ℝ) (k : Fin m) : ℝ := if hk : k.val < n then x ⟨k.val, hk⟩ else 0
  have he : Continuous e := continuous_pi fun k => by
    by_cases hk : k.val < n
    · let l : Fin n := ⟨k.val, hk⟩
      exact (continuous_apply l).congr fun x => by simp [e, l, hk]
    · simpa [e, hk] using (continuous_const : Continuous fun _ : Fin n → ℝ => (0 : ℝ))
  have heI : Injective e := by
    intro x y heq
    ext k
    simpa [e, k.isLt] using congrFun heq (Fin.castLE h.le k)
  have hej (x : Fin n → ℝ) : e x j = 0 := by simp [e, j]
  let V := (e ∘ f) '' U
  have hV : IsOpen V :=
    LiZhongExternal.Topology.invariance_of_domain_finiteDimensional _
      U hU (he.comp_continuousOn hf) (heI.comp_injOn hi)
  have hVzero (x : Fin m → ℝ) (hx : x ∈ V) : x j = 0 := by
    obtain ⟨y, -, rfl⟩ := hx
    exact hej (f y)
  obtain ⟨x, hx⟩ := hUn
  let y := e (f x)
  let p (t : ℝ) (k : Fin m) := y k + if k = j then t else 0
  have hp : Continuous p := continuous_pi fun k => by
    by_cases hk : k = j
    · have h₁ : Continuous fun t : ℝ => y k + t := continuous_const.add continuous_id
      exact h₁.congr fun t => by simp only [p, hk, ite_true]
    · exact (continuous_const : Continuous fun _ : ℝ => y k).congr fun t => by simp only [p, hk, ite_false, add_zero]
  have hp₀ : p 0 = y := by ext k; simp [p]
  have hy : y ∈ V := ⟨x, hx, rfl⟩
  have h₀ : (0 : ℝ) ∈ p ⁻¹' V := by
    change p 0 ∈ V
    rwa [hp₀]
  obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.1 ((hV.preimage hp).mem_nhds h₀)
  have hhalf : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have hz := hVzero (p (ε / 2)) (hBall hhalf)
  have hz₀ := hVzero y hy
  simp [p, hz₀, (half_pos hε).ne'] at hz

end Thurston
