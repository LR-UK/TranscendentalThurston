module

public import Thurston.Teichmuller.MarkedRigidity
public import Thurston.Teichmuller.InfiniteSheets

@[expose] public section

/-! # Uniqueness of the marked connected holomorphic realisation -/

open Set Function SurfaceDynamics LiZhongQC
open scoped Manifold ContDiff

namespace Thurston.TeichM

universe u

variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S} {g : ℕ}

/-- Equivalent target markings determine one biholomorphic conjugacy
of the two realisations, on their full domains. -/
theorem existsUnique_marked_biholomorphism_of_equivalent_targets
    {f : LocalMap S} (h : PullbackHyp (A : Set S) f)
    (R₁ R₂ : HolomorphicRealisation f (A : Set S))
    (htarget : MarkedStructure.Equiv (A : Set S)
      ⟨R₁.carrier, R₁.markTarget, R₁.markTarget_qc⟩
      ⟨R₂.carrier, R₂.markTarget, R₂.markTarget_qc⟩) :
    ∃! c : R₁.carrier ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ R₂.carrier,
      IsotopicToIdRel (A : Set S) ((R₁.markTarget.trans c.toHomeomorph).trans R₂.markTarget.symm) ∧
      (∀ u, R₂.markSource.symm (c u) ∈ (f.source : Set S) ↔
        R₁.markSource.symm u ∈ (f.source : Set S)) ∧
      ∀ u, R₁.markSource.symm u ∈ (f.source : Set S) →
        R₂.markTarget (f.totalize (R₂.markSource.symm (c u))) =
          c (R₁.markTarget (f.totalize (R₁.markSource.symm u))) := by
  let target (R : HolomorphicRealisation f (A : Set S)) : MarkedStructure S :=
    ⟨R.carrier, R.markTarget, R.markTarget_qc⟩
  let source (R : HolomorphicRealisation f (A : Set S)) : MarkedStructure S :=
    ⟨R.carrier, R.markSource, R.markSource_qc⟩
  have hpb (R : HolomorphicRealisation f (A : Set S)) : IsMarkedPullback f (target R) (source R) :=
    ⟨R.holomorphic, R.conformal⟩
  obtain ⟨hcover, hfront⟩ := h.descent _ _ (hpb R₁)
  obtain ⟨c, d, hc, hd, hdom, hconj⟩ :=
    exists_biholomorphic_comparison_of_isMarkedPullback_disc h.finite f h.continuous
      h.singularValues h.forward
      (countable_source_inter_preimage_of_isOpenMap h.finite.countable h.isOpenMap (hpb R₁))
      weylDescentProperty htarget (hpb R₁) (hpb R₂) hcover hfront
  obtain ⟨π, hπ⟩ := hcover
  letI : T2Space R₁.carrier := R₁.markTarget.t2Space
  letI : CompactSpace R₁.carrier := R₁.markTarget.compactSpace
  have heq {a b : R₁.carrier ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ R₂.carrier}
      (ha : IsotopicToIdRel (A : Set S) ((R₁.markTarget.trans a.toHomeomorph).trans R₂.markTarget.symm))
      (hb : IsotopicToIdRel (A : Set S) ((R₁.markTarget.trans b.toHomeomorph).trans R₂.markTarget.symm)) :
      a = b := by
    let k := a.trans b.symm
    have hk : IsotopicToIdRel (R₁.markTarget '' (A : Set S)) k.toHomeomorph := by
      apply ((ha.trans hb.symm).conj R₁.markTarget).congr
      intro z
      simp [k, Homeomorph.symm_trans_apply]
    have hkid := biholomorph_eq_refl_of_isotopicToIdRel (h.finite.image R₁.markTarget) hπ hk
    ext z
    have hz := DFunLike.congr_fun hkid z
    change b.symm (a z) = z at hz
    exact (b.apply_symm_apply (a z)).symm.trans (congrArg b hz)
  have hdTarget : IsotopicToIdRel (A : Set S)
      ((R₁.markTarget.trans d.toHomeomorph).trans R₂.markTarget.symm) := by
    apply ((R₁.isotopic.symm.trans hd).trans R₂.isotopic).congr
    intro x
    simp [target, source, Homeomorph.symm_trans_apply]
  have hcd := heq hc hdTarget
  refine ⟨c, ⟨hc, ?_, ?_⟩, fun b hb => heq hb.1 hc⟩
  · rw [hcd]
    exact hdom
  · intro u hu
    have e := hconj u hu
    rw [← hcd] at e
    exact e

/-- Strict decrease of an iterate suffices for marked biholomorphic
uniqueness. Every fixed point of the original pullback is fixed by the
same iterate. -/
theorem existsUnique_marked_biholomorphism_of_strict_pullback_iterate
    (hg : HasGenus S g) (hex : ¬ IsExceptionalType g A.card 0)
    {f : LocalMap S} (h : PullbackHyp (A : Set S) f) {k : ℕ}
    (hstrict : StrictlyDecreasesDist ((pullbackM hg hex h)^[k]))
    (R₁ R₂ : HolomorphicRealisation f (A : Set S)) :
    ∃! c : R₁.carrier ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ R₂.carrier,
      IsotopicToIdRel (A : Set S) ((R₁.markTarget.trans c.toHomeomorph).trans R₂.markTarget.symm) ∧
      (∀ u, R₂.markSource.symm (c u) ∈ (f.source : Set S) ↔
        R₁.markSource.symm u ∈ (f.source : Set S)) ∧
      ∀ u, R₁.markSource.symm u ∈ (f.source : Set S) →
        R₂.markTarget (f.totalize (R₂.markSource.symm (c u))) =
          c (R₁.markTarget (f.totalize (R₁.markSource.symm u))) := by
  let target (R : HolomorphicRealisation f (A : Set S)) : MarkedStructure S :=
    ⟨R.carrier, R.markTarget, R.markTarget_qc⟩
  let source (R : HolomorphicRealisation f (A : Set S)) : MarkedStructure S :=
    ⟨R.carrier, R.markSource, R.markSource_qc⟩
  have hpb (R : HolomorphicRealisation f (A : Set S)) : IsMarkedPullback f (target R) (source R) :=
    ⟨R.holomorphic, R.conformal⟩
  have hfixed (R : HolomorphicRealisation f (A : Set S)) :
      pullbackM hg hex h (Quotient.mk (MarkedStructure.setoid S (A : Set S)) (target R)) =
        Quotient.mk (MarkedStructure.setoid S (A : Set S)) (target R) := by
    change Teich.pullback h _ = _
    refine (Teich.pullback_mk h (hpb R)).trans (Quotient.sound ?_)
    refine ⟨Diffeomorph.refl 𝓘(ℂ) R.carrier ω, R.isotopic.congr fun x => rfl⟩
  have hiter (p : TeichM S A hg hex) (hp : pullbackM hg hex h p = p) (n : ℕ) :
      (pullbackM hg hex h)^[n] p = p := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, hp]
  have htarget : MarkedStructure.Equiv (A : Set S) (target R₁) (target R₂) :=
    Quotient.exact (hstrict.eq_of_fixed (hiter _ (hfixed R₁) k) (hiter _ (hfixed R₂) k))
  exact existsUnique_marked_biholomorphism_of_equivalent_targets h R₁ R₂ htarget

/-- In the infinite-sheeted case, any two holomorphic realisations are
conjugate by a unique biholomorphism in the marked isotopy class. -/
theorem existsUnique_marked_biholomorphism_of_realisations
    (hg : HasGenus S g) (hex : ¬ IsExceptionalType g A.card 0)
    {f : LocalMap S} (h : PullbackHyp (A : Set S) f) {x₀ y : S} (hy : y ∉ (A : Set S))
    (hinf : {x | x ∈ connectedComponentIn (regDomain f (A : Set S)) x₀ ∧
      f.totalize x = y}.Infinite)
    (R₁ R₂ : HolomorphicRealisation f (A : Set S)) :
    ∃! c : R₁.carrier ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ R₂.carrier,
      IsotopicToIdRel (A : Set S) ((R₁.markTarget.trans c.toHomeomorph).trans R₂.markTarget.symm) ∧
      (∀ u, R₂.markSource.symm (c u) ∈ (f.source : Set S) ↔
        R₁.markSource.symm u ∈ (f.source : Set S)) ∧
      ∀ u, R₁.markSource.symm u ∈ (f.source : Set S) →
        R₂.markTarget (f.totalize (R₂.markSource.symm (c u))) =
          c (R₁.markTarget (f.totalize (R₁.markSource.symm u))) := by
  letI : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have hAc : IsClosed (A : Set S) := A.finite_toSet.isClosed
  have hV : IsOpen (regDomain f (A : Set S)) := isOpen_regDomain h.continuous hAc
  have hstrict : StrictlyDecreasesDist (pullbackM hg hex h) :=
    strictlyDecreasesDist_pullback hg hex h hV.connectedComponentIn
      isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
      (hasInfiniteSheets_of_infinite_fibre f h.continuous hAc h.singularValues hy hinf)
  exact existsUnique_marked_biholomorphism_of_strict_pullback_iterate hg hex h
    (k := 1) (by simpa using hstrict) R₁ R₂

end Thurston.TeichM
