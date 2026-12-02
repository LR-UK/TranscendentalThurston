module

public import Thurston.Levy.SectionCoverDegreeOne
public import Thurston.Levy.ModelCapCollar
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Topology.Maps.Basic
public import TauCeti.Analysis.Normed.Module.Connected

@[expose] public section

/-! # Fill the puncture of a degree-one inverse disc -/

open Set Function Topology Metric TauCeti

namespace Thurston

/-- The local inverse of an unramified puncture determines a
degree-one component over a larger punctured disc. -/
theorem exists_homeomorph_of_punctured_ball_section
    {E : Type*} [TopologicalSpace E] [PathConnectedSpace E]
    {r R : ℝ} (hr : 0 < r) (hR : r ≤ R)
    {q : E → ↥(ball (0 : ℂ) R \ {0})} (hq : IsCoveringMap q)
    {s : C(↥(ball (0 : ℂ) r \ {0}), E)}
    (hs : ∀ z, (q (s z) : ℂ) = (z : ℂ)) :
    ∃ e : E ≃ₜ ↥(ball (0 : ℂ) R \ {0}), ⇑e = q := by
  let i : C(↥(ball (0 : ℂ) r \ {0}), ↥(ball (0 : ℂ) R \ {0})) :=
    ContinuousMap.inclusion fun _ hz => ⟨ball_subset_ball hR hz.1, hz.2⟩
  have hs' : q ∘ s = i := funext fun z => Subtype.ext (hs z)
  let _ : PathConnectedSpace ↥(ball (0 : ℂ) R \ {0}) :=
    isPathConnected_iff_pathConnectedSpace.1
      (isPathConnected_ball_sdiff_singleton (by simp [Complex.rank_real_complex]) _ (hr.trans_le hR))
  obtain ⟨x, hx⟩ := exists_surjective_fundamentalGroup_punctured_ball_inclusion hr hR
  exact exists_homeomorph_of_section_of_surjective_fundamentalGroup hq hs' x hx

/-- The inverse of a degree-one connected cover of a punctured disc
extends over its centre when it agrees with a local inverse there.
The section on the punctured piece and the local inverse are specified
in the same source surface. -/
theorem exists_filled_inverse_of_local_section
    {X Y E : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T1Space Y]
    [TopologicalSpace E] [PathConnectedSpace E]
    {a : Y} [PathConnectedSpace ↥({a}ᶜ : Set Y)]
    {U : TopologicalSpace.Opens Y} (ha : a ∈ U)
    {f : X → Y} (hf : Continuous f) (j : C(E, X))
    {q : E → ↥({a}ᶜ : Set Y)} (hq : IsCoveringMap q)
    (hj : ∀ e, f (j e) = (q e : Y))
    (s : C(U, X)) (hs : ∀ y, f (s y) = (y : Y))
    (lift : C(↥((U : Set Y) \ {a}), E))
    (hL : ∀ y, j (lift y) = s ⟨y, y.2.1⟩)
    (hQ : ∀ y, (q (lift y) : Y) = y)
    (b : ↥((U : Set Y) \ {a}))
    (hπ : Surjective (FundamentalGroup.map (ContinuousMap.inclusion
      (show (U : Set Y) \ {a} ⊆ {a}ᶜ from fun _ hy => hy.2)) b)) :
    ∃ g : C(Y, X), RightInverse g f ∧ IsEmbedding g ∧
      (∀ y : U, g y = s y) ∧ range g = range s ∪ range j := by
  classical
  let i := ContinuousMap.inclusion (show (U : Set Y) \ {a} ⊆ {a}ᶜ from fun _ hy => hy.2)
  have hi : q ∘ lift = i := funext fun y => Subtype.ext (hQ y)
  obtain ⟨H, hH⟩ := exists_homeomorph_of_section_of_surjective_fundamentalGroup hq hi b hπ
  let g (y : Y) : X := if h : y = a then s ⟨a, ha⟩ else j (H.symm ⟨y, h⟩)
  have hS (y : U) : g y = s y := by
    by_cases hy : (y : Y) = a
    · rw [show g (y : Y) = s ⟨a, ha⟩ from dite_eq_left hy]
      exact congrArg s (Subtype.ext hy.symm)
    · rw [show g (y : Y) = j (H.symm ⟨(y : Y), hy⟩) from dite_eq_right hy]
      let u : ↥((U : Set Y) \ {a}) := ⟨y, y.2, hy⟩
      have he : H (lift u) = ⟨(y : Y), hy⟩ := by
        rw [hH]
        exact Subtype.ext (hQ u)
      rw [← he, H.symm_apply_apply, hL u]
  have hgu : ContinuousOn g (U : Set Y) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact s.continuous.congr (fun y => (hS y).symm)
  have hgpunct : ContinuousOn g ({a}ᶜ : Set Y) := by
    rw [continuousOn_iff_continuous_domRestrict]
    apply (j.continuous.comp H.symm.continuous).congr
    intro y
    change j (H.symm y) = g (y : Y)
    unfold g
    rw [dite_eq_right (show (y : Y) ≠ a from y.2)]
  have hUnion : (U : Set Y) ∪ {a}ᶜ = univ := by
    apply eq_univ_of_forall
    intro y
    rcases eq_or_ne y a with rfl | hy
    · exact Or.inl ha
    · exact Or.inr hy
  have hc := hgu.union_of_isOpen hgpunct U.isOpen isClosed_singleton.isOpen_compl
  rw [hUnion, continuousOn_univ] at hc
  have hgf : RightInverse g f := by
    intro y
    rcases eq_or_ne y a with rfl | hy
    · rw [show g y = s ⟨y, ha⟩ from hS ⟨y, ha⟩]
      exact hs ⟨y, ha⟩
    · rw [show g y = j (H.symm ⟨y, hy⟩) from dite_eq_right hy, hj, ← hH, H.apply_symm_apply]
  refine ⟨⟨g, hc⟩, hgf, hgf.isEmbedding hf hc, hS, ?_⟩
  change range g = range s ∪ range j
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    rcases eq_or_ne y a with rfl | hy
    · exact Or.inl ⟨⟨y, ha⟩, (hS ⟨y, ha⟩).symm⟩
    · exact Or.inr ⟨H.symm ⟨y, hy⟩, (show g y = j (H.symm ⟨y, hy⟩) from dite_eq_right hy).symm⟩
  · rintro (⟨y, rfl⟩ | ⟨z, rfl⟩)
    · exact ⟨y, hS y⟩
    · refine ⟨H z, ?_⟩
      change g (H z : Y) = j z
      unfold g
      rw [dite_eq_right (show (H z : Y) ≠ a from (H z).2)]
      exact congrArg j (H.symm_apply_apply z)

end Thurston
