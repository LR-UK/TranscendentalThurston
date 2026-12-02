module

public import Thurston.Cylinder.ExteriorConformal
public import Thurston.Topology.CountableFibre
public import LiZhongQC.Ch07.S26_TeichmullerUniqueness

@[expose] public section

/-! # The iterate preimages of the marks are countable (area clause, bad set)

For a countable set of marks `A` with `f⁻¹(A) ∩ W` countable and `f` a local homeomorphism off
`f⁻¹(A)` (`isLocalHomeomorphOn_regDomain`), the points of the `k`-th iterate domain landing in `A`
form a countable set (induction: one more step either lands in `A`, a countable set by hypothesis,
or is a regular point, where fibres are countable).

* `countable_iteratePreimage`, `zeros_countable_of_secondCountable`.
-/

open Set Topology

namespace Thurston

variable {S : Type*} [TopologicalSpace S] [SecondCountableTopology S]

/-- **Countable iterate preimages of the marks.** -/
theorem countable_iteratePreimage {f : SurfaceDynamics.LocalMap S} {A : Set S} (hAc : A.Countable)
    (hcount : ((f.source : Set S) ∩ f.totalize ⁻¹' A).Countable)
    (hloc : IsLocalHomeomorphOn f.totalize ((f.source : Set S) ∩ f.totalize ⁻¹' Aᶜ)) (k : ℕ) :
    {x | x ∈ f.iterateDomain k ∧ f.totalize^[k] x ∈ A}.Countable := by
  induction k with
  | zero => simpa using hAc
  | succ k ih =>
    have hsub : {x | x ∈ f.iterateDomain (k + 1) ∧ f.totalize^[k + 1] x ∈ A} ⊆
        ((f.source : Set S) ∩ f.totalize ⁻¹' A) ∪
          (((f.source : Set S) ∩ f.totalize ⁻¹' Aᶜ) ∩
            f.totalize ⁻¹' {x | x ∈ f.iterateDomain k ∧ f.totalize^[k] x ∈ A}) := by
      rintro x ⟨hx, hxA⟩
      rw [f.mem_iterateDomain_succ] at hx
      rw [Function.iterate_succ_apply] at hxA
      by_cases h : f.totalize x ∈ A
      · exact Or.inl ⟨hx.1, h⟩
      · exact Or.inr ⟨⟨hx.1, h⟩, hx.2, hxA⟩
    exact (hcount.union (IsLocalHomeomorphOn.countable_inter_preimage hloc ih)).mono hsub


open LiZhongQC in
/-- **Zeros of a holomorphic quadratic differential on a second-countable surface are countable**
(the compact case is Li–Zhong `s26v_b_zeros_countable`; here a countable chart cover). -/
theorem zeros_countable_of_secondCountable {S₀ : Type*} [TopologicalSpace S₀] [ChartedSpace ℂ S₀]
    [T2Space S₀] [ConnectedSpace S₀] [SecondCountableTopology S₀] {q : S₀ → ℂ → ℂ}
    (hq : IsHolQuadDiff q) (hne : q ≠ 0) : {z₀ : S₀ | q z₀ (chartAt ℂ z₀ z₀) = 0}.Countable := by
  obtain ⟨t, htc, ht⟩ := TopologicalSpace.countable_cover_nhds
    (f := fun x : S₀ => (chartAt ℂ x).source)
    (fun x => (chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x))
  refine (htc.biUnion fun x _ =>
    (s26u_zeros_countable hq hne x).image (chartAt ℂ x).symm).mono ?_
  intro z₀ hz₀
  obtain ⟨x, hxt, hx⟩ := mem_iUnion₂.1 (ht.symm ▸ mem_univ z₀ : z₀ ∈ ⋃ x ∈ t, (chartAt ℂ x).source)
  refine mem_iUnion₂.2 ⟨x, hxt, chartAt ℂ x z₀, ⟨(chartAt ℂ x).map_source hx, ?_⟩,
    (chartAt ℂ x).left_inv hx⟩
  by_contra h
  have h1 := (s26u_isRegularPoint_iff hq x ((chartAt ℂ x).map_source hx)).2 h
  rw [(chartAt ℂ x).left_inv hx] at h1
  exact h1 hz₀
end Thurston
