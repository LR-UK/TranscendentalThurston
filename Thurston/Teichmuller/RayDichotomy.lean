module

public import Thurston.Teichmuller.InfiniteSheets
public import Thurston.Metric.DecayingSpanDimension

@[expose] public section

/-! # `prop:ray-dichotomy` from an interface for measured foliations

`FoliationData T M Q o` bundles the measured-foliation inputs of `lem:ray` on a metric space `T`
(Teichmüller space) with base point `o`. Its fields are listed in `RayDecay.lean` and
`docs/STAGE3-TEICHMULLER-ROADMAP.md` §2:
- `N_X = Mod_X^{-1/2}`, intersection `i`, and Teichmüller rays `ray q` from `o` with vertical
  foliations `vert q`;
- distortion and its attained maximum (`eq:distance-duality`), compactness of the unit ball;
- the intersection axioms and the finite-dimensional Euclidean model of measured foliations.

A **generalised Thurston obstruction** (`def:generalised`) is a direction `q` with
`N_{σ^k X_t}(vert q) ≤ B e^{-t}` for all `t ≥ 0` and all `k`. Equivalently,
`Mod_{σ^k X_t}(G) ≥ B^{-2} e^{2t}`.

* `FoliationData.exists_obstruction`: an unbounded orbit gives an obstruction (`lem:ray`).
* `FoliationData.not_fixed_and_obstruction`: an attracting fixed point excludes obstructions,
  by continuity of `N` at the fixed point.
* `FoliationData.ray_dichotomy`: for a strict contraction of a proper space, exactly one of the two
  alternatives holds.
* `TeichM.ray_dichotomy` (`prop:ray-dichotomy`): for the Thurston pullback under the standing
  hypotheses and infinite degree on a component of `W_reg`, given `FoliationData` on `TeichM`.

What remains for the unconditional statement is the construction of `FoliationData` on `TeichM`.
That is the measured-foliation library: Hubbard–Masur, Kerckhoff or modulus duality, and Gardiner.
-/

universe u

open Set Filter Topology SurfaceDynamics LiZhongQC
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

/-- **The measured-foliation inputs of the ray argument** on a metric space `T` with base point
`o`. -/
structure FoliationData (T M Q : Type*) [MetricSpace T] [TopologicalSpace M]
    [TopologicalSpace Q] (o : T) where
  /-- `N_X(F) = Mod_X(F)^{-1/2}`. -/
  N : T → M → ℝ
  /-- Intersection number. -/
  i : M → M → ℝ
  /-- The Teichmüller ray from `o` with initial unit differential `q`. -/
  ray : Q → ℝ → T
  /-- The vertical foliation of `q`. -/
  vert : Q → M
  N_cont : Continuous fun p : T × M => N p.1 p.2
  N_nonneg : ∀ X F, 0 ≤ N X F
  lip : ∀ X Y F, N Y F ≤ Real.exp (dist X Y) * N X F
  max : ∀ X Y (c : ℝ), 0 < c → ∃ U, N X U = c ∧ N Y U = c * Real.exp (dist X Y)
  compact : IsCompact {F | N o F ≤ 1}
  ray_cont : Continuous fun p : Q × ℝ => ray p.1 p.2
  geod : ∀ q a b, 0 ≤ a → 0 ≤ b → dist (ray q a) (ray q b) = |a - b|
  ray_zero : ∀ q, ray q 0 = o
  surj : ∀ Y, ∃ q, ray q (dist o Y) = Y
  vert_cont : Continuous vert
  vert_ray : ∀ q s, 0 ≤ s → N (ray q s) (vert q) = Real.exp (-s)
  i_nonneg : ∀ H L, 0 ≤ i H L
  i_symm : ∀ H L, i H L = i L H
  i_le : ∀ X H L, i H L ≤ N X H * N X L
  dual : ∀ X H, ∃ L, N X L ≤ 1 ∧ N X H ≤ i H L
  zero : ∃ Z, ∀ L, i Z L = 0
  scale : ∀ c : ℝ, 0 ≤ c → ∀ H, ∃ H', ∀ L, i H' L = c * i H L
  add : ∀ H H', i H H' = 0 → ∃ K, ∀ L, i K L = i H L + i H' L
  /-- The dimension of the Euclidean model of measured foliations. -/
  euclideanDimension : ℕ
  /-- The measured-foliation topology is that of a finite real power. -/
  euclideanModel : M ≃ₜ (Fin euclideanDimension → ℝ)
  /-- Continuity of intersection functions gives continuity in the foliation topology. -/
  continuous_of_intersection : ∀ {Z : Type} [TopologicalSpace Z] (H : Z → M),
    (∀ L, Continuous (fun z => i (H z) L)) → Continuous H

namespace FoliationData

variable {T M Q : Type*} [MetricSpace T] [TopologicalSpace M] [TopologicalSpace Q] {o : T}

/-- `q` defines a **generalised Thurston obstruction** for `σ` with constant `B`
(`def:generalised`, with `c = B^{-2}`). -/
def IsObstruction (F : FoliationData T M Q o) (σ : T → T) (q : Q) (B : ℝ) : Prop :=
  ∀ t, 0 ≤ t → ∀ k : ℕ, F.N (σ^[k] (F.ray q t)) (F.vert q) ≤ B * Real.exp (-t)

/-- **`lem:ray`:** an unbounded orbit gives a generalised Thurston obstruction. -/
theorem exists_obstruction [FirstCountableTopology M] [CompactSpace Q] [FirstCountableTopology Q]
    (F : FoliationData T M Q o) {σ : T → T} (hσ : ∀ x y, dist (σ x) (σ y) ≤ dist x y)
    (horb : ¬ Bornology.IsBounded (range fun n => σ^[n] o)) :
    ∃ q B, 0 ≤ B ∧ F.IsObstruction σ q B :=
  exists_ray_bound_of_intersection σ hσ o horb F.N F.N_cont F.N_nonneg F.lip F.max F.compact
    F.ray F.ray_cont F.geod F.ray_zero F.surj F.vert F.vert_cont F.vert_ray F.i F.i_nonneg
    F.i_le F.dual fun q =>
      finite_decaying_span_of_euclidean_model (F.ray q) F.N_nonneg F.i_nonneg F.i_symm F.i_le
        F.zero F.scale F.add F.euclideanModel F.euclideanModel.continuous
        F.euclideanModel.injective F.continuous_of_intersection

/-- **An attracting fixed point excludes obstructions.** -/
theorem not_fixed_and_obstruction (F : FoliationData T M Q o) {σ : T → T} {p : T}
    (hp : ∀ x, Tendsto (fun n => σ^[n] x) atTop (𝓝 p)) {q : Q} {B : ℝ}
    (hob : F.IsObstruction σ q B) : False := by
  set d₀ := dist p (F.ray q 0) with hd₀
  -- `N_p(vert q) ≥ e^{-d₀} > 0`
  have hpos : Real.exp (-d₀) ≤ F.N p (F.vert q) := by
    have h1 := F.lip p (F.ray q 0) (F.vert q)
    rw [F.vert_ray q 0 le_rfl, neg_zero, Real.exp_zero] at h1
    have h2 : Real.exp (-d₀) * Real.exp d₀ = 1 := by rw [← Real.exp_add]; simp
    calc Real.exp (-d₀) = Real.exp (-d₀) * 1 := (mul_one _).symm
      _ ≤ Real.exp (-d₀) * (Real.exp d₀ * F.N p (F.vert q)) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = F.N p (F.vert q) := by rw [← mul_assoc, h2, one_mul]
  -- `N_p(vert q) ≤ B e^{-t}` for every `t`
  have hle : ∀ t, 0 ≤ t → F.N p (F.vert q) ≤ B * Real.exp (-t) := by
    intro t ht
    have hlim : Tendsto (fun k => F.N (σ^[k] (F.ray q t)) (F.vert q)) atTop
        (𝓝 (F.N p (F.vert q))) :=
      (F.N_cont.tendsto (p, F.vert q)).comp ((hp _).prodMk_nhds tendsto_const_nhds)
    exact le_of_tendsto hlim (Eventually.of_forall fun k => hob t ht k)
  -- choose `t` with `B e^{-t} < e^{-d₀}`
  have hT : Tendsto (fun t : ℝ => B * Real.exp (-t)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul B
  obtain ⟨t, ht, ht0⟩ := ((hT.eventually (gt_mem_nhds (Real.exp_pos (-d₀)))).and
    (eventually_ge_atTop (0 : ℝ))).exists
  linarith [hle t ht0]

/-- **The ray dichotomy** for a strict contraction of a proper metric space: exactly one of a
unique attracting fixed point and a generalised Thurston obstruction. -/
theorem ray_dichotomy [ProperSpace T] [FirstCountableTopology M] [CompactSpace Q]
    [FirstCountableTopology Q] (F : FoliationData T M Q o) {σ : T → T}
    (hσ : StrictlyDecreasesDist σ) :
    Xor (∃ p, σ p = p ∧ (∀ q, σ q = q → q = p) ∧ ∀ x, Tendsto (fun n => σ^[n] x) atTop (𝓝 p))
      (∃ q B, 0 ≤ B ∧ F.IsObstruction σ q B) := by
  rcases hσ.fixedPoint_or_forall_unbounded with ⟨p, hp, huniq, hconv⟩ | hunb
  · refine Or.inl ⟨⟨p, hp, huniq, hconv⟩, ?_⟩
    rintro ⟨q, B, -, hob⟩
    exact F.not_fixed_and_obstruction hconv hob
  · refine Or.inr ⟨F.exists_obstruction hσ.dist_le (hunb o), ?_⟩
    rintro ⟨p, -, -, hconv⟩
    exact hunb o (Metric.isBounded_range_of_tendsto _ (hconv o))

end FoliationData

namespace TeichM

variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S} {g : ℕ}

/-- **`prop:ray-dichotomy`** for the Thurston pullback, given the measured-foliation inputs on
`Teich(S, A)`. Assume the standing hypotheses and infinite degree on a component of `W_reg`.
Then exactly one holds: `σ` has a unique fixed point attracting every orbit, or `σ` admits a
generalised Thurston obstruction. -/
theorem ray_dichotomy (hg : HasGenus S g) (hex : ¬ IsExceptionalType g A.card 0)
    {f : LocalMap S} (h : PullbackHyp (A : Set S) f) {x₀ y : S} (hy : y ∉ (A : Set S))
    (hinf : {x | x ∈ connectedComponentIn (regDomain f (A : Set S)) x₀ ∧
      f.totalize x = y}.Infinite)
    {M Q : Type*} [TopologicalSpace M] [FirstCountableTopology M] [TopologicalSpace Q]
    [CompactSpace Q] [FirstCountableTopology Q] {o : TeichM S A hg hex}
    (F : FoliationData (TeichM S A hg hex) M Q o) :
    Xor (∃ p, pullbackM hg hex h p = p ∧ (∀ q, pullbackM hg hex h q = q → q = p) ∧
        ∀ x, Tendsto (fun n => (pullbackM hg hex h)^[n] x) atTop (𝓝 p))
      (∃ q B, 0 ≤ B ∧ F.IsObstruction (pullbackM hg hex h) q B) := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have hAc : IsClosed (A : Set S) := A.finite_toSet.isClosed
  have hV : IsOpen (regDomain f (A : Set S)) := isOpen_regDomain h.continuous hAc
  exact F.ray_dichotomy (strictlyDecreasesDist_pullback hg hex h hV.connectedComponentIn
    isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
    (hasInfiniteSheets_of_infinite_fibre f h.continuous hAc h.singularValues hy hinf))

end TeichM

end Thurston

end
