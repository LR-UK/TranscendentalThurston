module

public import Thurston.Teichmuller.RayDichotomy

@[expose] public section

/-! # Bounded pullback orbits when an iterate strictly decreases distances -/

open Set Filter Topology Function Metric

namespace Thurston

/-- A nonexpanding map with a strictly distance-decreasing iterate has
a unique attracting fixed point whenever some orbit is bounded. -/
theorem fixedPoint_or_forall_unbounded_of_strict_iterate
    {X : Type*} [MetricSpace X] [ProperSpace X] {σ : X → X}
    (hσ : LipschitzWith 1 σ) {m : ℕ} (hm : StrictlyDecreasesDist (σ^[m])) :
    (∃ p, σ p = p ∧ (∀ q, σ q = q → q = p) ∧
        ∀ x, Tendsto (fun n => σ^[n] x) atTop (𝓝 p)) ∨
      ∀ x, ¬ Bornology.IsBounded (range fun n => σ^[n] x) := by
  by_cases h : ∃ x, Bornology.IsBounded (range fun n => σ^[n] x)
  · left
    obtain ⟨x₀, hx₀⟩ := h
    let τ := σ^[m]
    have hB : Bornology.IsBounded (range fun n => τ^[n] x₀) := hx₀.subset (by
      rintro _ ⟨n, rfl⟩
      refine ⟨m * n, ?_⟩
      change σ^[m * n] x₀ = τ^[n] x₀
      rw [Function.iterate_mul])
    obtain ⟨p, hp⟩ := hm.exists_fixedPoint_of_isBounded_orbit hB
    have hcomm : τ (σ p) = σ p := by
      calc
        τ (σ p) = σ^[m + 1] p := (Function.iterate_succ_apply σ m p).symm
        _ = σ (τ p) := Function.iterate_succ_apply' σ m p
        _ = σ p := congrArg σ hp
    have hpσ : σ p = p := hm.eq_of_fixed hcomm hp
    have hfix (x : X) (hx : σ x = x) (n : ℕ) : σ^[n] x = x := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', ih, hx]
    refine ⟨p, hpσ, fun q hq => hm.eq_of_fixed (hfix q hq m) hp, fun x => ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k, hk⟩ := Metric.tendsto_atTop.1 (hm.tendsto_iterate_of_fixed hp x) ε hε
    have hmk : dist (σ^[m * k] x) p < ε := by
      rw [Function.iterate_mul]
      exact hk k le_rfl
    refine ⟨m * k, fun n hn => ?_⟩
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm, Function.iterate_add_apply]
    have hle := (hσ.iterate l).dist_le_mul (σ^[m * k] x) p
    rw [hfix p hpσ l, one_pow, NNReal.coe_one, one_mul] at hle
    exact hle.trans_lt hmk
  · right
    push Not at h
    exact h

namespace FoliationData

/-- The finite-degree ray dichotomy applies the bounded-orbit argument
to a strictly contracting iterate. The obstruction still controls
all powers of the original pullback. -/
theorem ray_dichotomy_of_strict_iterate
    {T M Q : Type*} [MetricSpace T] [ProperSpace T] [TopologicalSpace M] [FirstCountableTopology M]
    [TopologicalSpace Q] [CompactSpace Q] [FirstCountableTopology Q] {o : T}
    (F : FoliationData T M Q o) {σ : T → T} (hσ : LipschitzWith 1 σ)
    {m : ℕ} (hm : StrictlyDecreasesDist (σ^[m])) :
    Xor (∃ p, σ p = p ∧ (∀ q, σ q = q → q = p) ∧ ∀ x, Tendsto (fun n => σ^[n] x) atTop (𝓝 p))
      (∃ q B, 0 ≤ B ∧ F.IsObstruction σ q B) := by
  rcases fixedPoint_or_forall_unbounded_of_strict_iterate hσ hm with ⟨p, hp, hu, hc⟩ | hb
  · exact Or.inl ⟨⟨p, hp, hu, hc⟩, fun ⟨_, _, _, h⟩ => F.not_fixed_and_obstruction hc h⟩
  · have hle (x y : T) : dist (σ x) (σ y) ≤ dist x y := by simpa using hσ.dist_le_mul x y
    refine Or.inr ⟨F.exists_obstruction hle (hb o), ?_⟩
    rintro ⟨p, -, -, hc⟩
    exact hb o (Metric.isBounded_range_of_tendsto _ (hc o))

end FoliationData
end Thurston
