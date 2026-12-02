module

public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Topology.Sequences
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

/-! # Maps that strictly decrease distances

This is the metric part of `prop:ray-dichotomy` in *The transcendental
Thurston Theorem* (draft of 25 November 2026), stated abstractly. Let `σ` be a
self-map of a proper metric space with `d(σx, σy) < d(x, y)` whenever `x ≠ y`.
In the paper, `lem:strict-pullback` supplies this for the pullback on the
finite-dimensional Teichmüller space, and closed bounded balls there are
compact.

* If some orbit is bounded, `σ` has a fixed point
  (`exists_fixedPoint_of_isBounded_orbit`). The proof minimises the
  displacement `d(Y, σY)` on the compact closure of the orbit.
* A fixed point is unique (`StrictlyDecreasesDist.eq_of_fixed`), and every
  orbit converges to it (`tendsto_iterate_of_fixed`).
* Consequently, either there is a unique fixed point attracting every orbit,
  or every orbit is unbounded (`fixedPoint_or_forall_unbounded`), and not both.
-/

open Set Filter Topology Metric

namespace Thurston

variable {X : Type*} [MetricSpace X]

/-- `σ` strictly decreases the distance between any two different points. -/
def StrictlyDecreasesDist (σ : X → X) : Prop :=
  ∀ x y, x ≠ y → dist (σ x) (σ y) < dist x y

namespace StrictlyDecreasesDist

variable {σ : X → X}

theorem dist_le (hσ : StrictlyDecreasesDist σ) (x y : X) : dist (σ x) (σ y) ≤ dist x y := by
  rcases eq_or_ne x y with rfl | h
  · simp
  · exact (hσ x y h).le

theorem lipschitzWith (hσ : StrictlyDecreasesDist σ) : LipschitzWith 1 σ :=
  LipschitzWith.of_dist_le_mul fun x y => by simpa using hσ.dist_le x y

theorem continuous (hσ : StrictlyDecreasesDist σ) : Continuous σ :=
  hσ.lipschitzWith.continuous

/-- A fixed point is unique. -/
theorem eq_of_fixed (hσ : StrictlyDecreasesDist σ) {p q : X} (hp : σ p = p) (hq : σ q = q) :
    p = q := by
  by_contra h
  have := hσ p q h
  rw [hp, hq] at this
  exact lt_irrefl _ this

/-- The orbit of any point stays in the closed ball about a fixed point. -/
theorem dist_iterate_le (hσ : StrictlyDecreasesDist σ) {p : X} (hp : σ p = p) (x : X)
    (n : ℕ) : dist (σ^[n] x) p ≤ dist x p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    calc dist (σ (σ^[n] x)) p = dist (σ (σ^[n] x)) (σ p) := by rw [hp]
      _ ≤ dist (σ^[n] x) p := hσ.dist_le _ _
      _ ≤ dist x p := ih

/-- Every orbit is bounded when there is a fixed point. -/
theorem isBounded_orbit_of_fixed (hσ : StrictlyDecreasesDist σ) {p : X} (hp : σ p = p)
    (x : X) : Bornology.IsBounded (range fun n => σ^[n] x) :=
  isBounded_closedBall.subset (by
    rintro _ ⟨n, rfl⟩
    exact hσ.dist_iterate_le hp x n)

/-- The two alternatives exclude each other (on a nonempty space). -/
theorem not_fixed_and_unbounded (hσ : StrictlyDecreasesDist σ) {p : X} (hp : σ p = p) :
    ¬ ∀ x, ¬ Bornology.IsBounded (range fun n => σ^[n] x) := fun h =>
  h p (hσ.isBounded_orbit_of_fixed hp p)

variable [ProperSpace X]

/-- **A bounded orbit gives a fixed point.** -/
theorem exists_fixedPoint_of_isBounded_orbit (hσ : StrictlyDecreasesDist σ) {x₀ : X}
    (hb : Bornology.IsBounded (range fun n => σ^[n] x₀)) : ∃ p, σ p = p := by
  have hK : IsCompact (closure (range fun n => σ^[n] x₀)) := hb.isCompact_closure
  have hKne : (closure (range fun n => σ^[n] x₀)).Nonempty :=
    ⟨x₀, subset_closure ⟨0, rfl⟩⟩
  have hmaps : MapsTo σ (closure (range fun n => σ^[n] x₀))
      (closure (range fun n => σ^[n] x₀)) := by
    have h : MapsTo σ (range fun n => σ^[n] x₀) (range fun n => σ^[n] x₀) := by
      rintro _ ⟨n, rfl⟩
      exact ⟨n + 1, Function.iterate_succ_apply' σ n x₀⟩
    exact h.closure hσ.continuous
  obtain ⟨Y, hYK, hYmin⟩ := hK.exists_isMinOn hKne
    (continuous_id.dist hσ.continuous).continuousOn
  refine ⟨Y, ?_⟩
  by_contra hne
  have hlt := hσ Y (σ Y) (fun h => hne h.symm)
  have hle := isMinOn_iff.1 hYmin (σ Y) (hmaps hYK)
  simp only [id] at hle
  linarith

/-- **Every orbit converges to the fixed point.** -/
theorem tendsto_iterate_of_fixed (hσ : StrictlyDecreasesDist σ) {p : X} (hp : σ p = p)
    (x : X) : Tendsto (fun n => σ^[n] x) atTop (𝓝 p) := by
  set a : ℕ → ℝ := fun n => dist (σ^[n] x) p with ha
  have hanti : Antitone a := antitone_nat_of_succ_le fun n => by
    simp only [ha]
    rw [Function.iterate_succ_apply']
    calc dist (σ (σ^[n] x)) p = dist (σ (σ^[n] x)) (σ p) := by rw [hp]
      _ ≤ dist (σ^[n] x) p := hσ.dist_le _ _
  have hbdd : BddBelow (range a) := ⟨0, by rintro _ ⟨n, rfl⟩; exact dist_nonneg⟩
  have har : Tendsto a atTop (𝓝 (⨅ n, a n)) := tendsto_atTop_ciInf hanti hbdd
  set r := ⨅ n, a n
  have hball : ∀ n, σ^[n] x ∈ closedBall p (dist x p) := fun n => hσ.dist_iterate_le hp x n
  obtain ⟨Y, -, φ, hφ, hlim⟩ := (isCompact_closedBall p (dist x p)).tendsto_subseq hball
  have hYr : dist Y p = r :=
    tendsto_nhds_unique (hlim.dist tendsto_const_nhds) (har.comp hφ.tendsto_atTop)
  have hlim' : Tendsto (fun k => σ^[φ k + 1] x) atTop (𝓝 (σ Y)) := by
    simp only [Function.iterate_succ_apply']
    exact (hσ.continuous.tendsto Y).comp hlim
  have hφ1 : Tendsto (fun k => φ k + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop
  have hσYr : dist (σ Y) p = r :=
    tendsto_nhds_unique (hlim'.dist tendsto_const_nhds) (har.comp hφ1)
  have hYp : Y = p := by
    by_contra h
    have := hσ Y p h
    rw [hp] at this
    linarith
  have hr : r = 0 := by
    rw [← hYr, hYp, dist_self]
  rw [tendsto_iff_dist_tendsto_zero]
  rw [hr] at har
  exact har

/-- **Dichotomy.** Either `σ` has a unique fixed point and every orbit
converges to it, or every orbit is unbounded. -/
theorem fixedPoint_or_forall_unbounded (hσ : StrictlyDecreasesDist σ) :
    (∃ p, σ p = p ∧ (∀ q, σ q = q → q = p) ∧
        ∀ x, Tendsto (fun n => σ^[n] x) atTop (𝓝 p)) ∨
      ∀ x, ¬ Bornology.IsBounded (range fun n => σ^[n] x) := by
  by_cases h : ∃ x, Bornology.IsBounded (range fun n => σ^[n] x)
  · left
    obtain ⟨x, hx⟩ := h
    obtain ⟨p, hp⟩ := hσ.exists_fixedPoint_of_isBounded_orbit hx
    exact ⟨p, hp, fun q hq => hσ.eq_of_fixed hq hp, hσ.tendsto_iterate_of_fixed hp⟩
  · right
    push Not at h
    exact h

end StrictlyDecreasesDist

end Thurston
