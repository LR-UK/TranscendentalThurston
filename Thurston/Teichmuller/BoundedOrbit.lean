module

public import Thurston.Teichmuller.StrictDecrease
public import Thurston.Teichmuller.LZProper
public import Thurston.Metric.StrictContraction

@[expose] public section

/-! # The bounded-orbit alternative for the pullback (SD6)

The pullback `σ` acts on the proper metric space `TeichM S A hg hex` (`LZProper.lean`).

* `TeichM.strictlyDecreasesDist_pullback`: under the hypotheses of strict decrease
  (`teichDist_lt_of_isMarkedPullback`), `σ` strictly decreases distances between distinct points.
* `TeichM.pullback_fixed_or_unbounded` (the first half of `prop:ray-dichotomy`): either `σ` has
  a unique fixed point, which attracts every orbit, or every orbit is unbounded. This follows from
  `StrictlyDecreasesDist.fixedPoint_or_forall_unbounded`.
-/

universe u

open Set Filter Topology SurfaceDynamics LiZhongQC
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

namespace TeichM

variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S} {g : ℕ}

/-- The pullback `σ` as a self-map of the metric space `TeichM S A hg hex`. -/
def pullbackM (hg : HasGenus S g) (hex : ¬ IsExceptionalType g A.card 0) {f : LocalMap S}
    (h : PullbackHyp (A : Set S) f) : TeichM S A hg hex → TeichM S A hg hex :=
  Teich.pullback h

/-- **`σ` strictly decreases the Teichmüller distance.** -/
theorem strictlyDecreasesDist_pullback (hg : HasGenus S g) (hex : ¬ IsExceptionalType g A.card 0)
    {f : LocalMap S} (h : PullbackHyp (A : Set S) f) {V₀ : Set S} (hV₀ : IsOpen V₀)
    (hV₀c : IsPreconnected V₀) (hV₀reg : V₀ ⊆ regDomain f (A : Set S))
    (hsh : HasInfiniteSheets f V₀) :
    StrictlyDecreasesDist (pullbackM hg hex h) := by
  intro X Y hXY
  induction X using Quotient.inductionOn with
  | h m₁ =>
  induction Y using Quotient.inductionOn with
  | h m₂ =>
  obtain ⟨K₀, hK₀, hfqc⟩ := h.qc
  have hd : 0 < MarkedStructure.teichDist (A : Set S) m₁ m₂ := by
    refine lt_of_le_of_ne (MarkedStructure.teichDist_nonneg m₁ m₂) fun h0 => hXY ?_
    exact Teich.eq_of_dist_eq_zero hg hex h0.symm
  exact teichDist_lt_of_isMarkedPullback hg hex f h.continuous h.singularValues h.forward
    h.isOpenMap hK₀ hfqc h.isolated h.descent hV₀ hV₀c hV₀reg hsh (h.isMarkedPullback_pb m₁)
    (h.isMarkedPullback_pb m₂) hd

/-- **The bounded-orbit alternative** (first half of `prop:ray-dichotomy`). Either `σ` has a unique
fixed point attracting every orbit, or every orbit of `σ` is unbounded. -/
theorem pullback_fixed_or_unbounded (hg : HasGenus S g) (hex : ¬ IsExceptionalType g A.card 0)
    {f : LocalMap S} (h : PullbackHyp (A : Set S) f) {V₀ : Set S} (hV₀ : IsOpen V₀)
    (hV₀c : IsPreconnected V₀) (hV₀reg : V₀ ⊆ regDomain f (A : Set S))
    (hsh : HasInfiniteSheets f V₀) :
    (∃ p : TeichM S A hg hex, pullbackM hg hex h p = p ∧
        (∀ q : TeichM S A hg hex, pullbackM hg hex h q = q → q = p) ∧
        ∀ x : TeichM S A hg hex, Tendsto (fun n => (pullbackM hg hex h)^[n] x) atTop (𝓝 p)) ∨
      ∀ x : TeichM S A hg hex,
        ¬ Bornology.IsBounded (range fun n => (pullbackM hg hex h)^[n] x) :=
  (strictlyDecreasesDist_pullback hg hex h hV₀ hV₀c hV₀reg hsh).fixedPoint_or_forall_unbounded

end TeichM

end Thurston

end
