module

public import Thurston.Levy.LimitingCover
public import TauCeti.Topology.Homotopy.Monodromy.Basic

@[expose] public section

/-! # The named sheets are actual points of the connected limiting cover -/

open Set Function TauCeti TauCeti.UniversalCover

noncomputable section

namespace Thurston

variable {P : Type*} [TopologicalSpace P] [LocallyPathConnectedSpace P]
  [SemilocallySimplyConnectedSpace P]

/-- The distinguished fibre of the associated connected cover is identified
with the cosets of its closed-lift subgroup. -/
def limitingCoverFiberEquiv (p : P) (H : Subgroup (FundamentalGroup P p)) :
    subgroupQuotientProj p H ⁻¹' {p} ≃ (FundamentalGroup P p ⧸ H) :=
  (IsCoveringMap.fiberEquivQuotientRange (isCoveringMap_subgroupQuotientProj p H)
    (SubgroupQuotient.basepointFiber p H)).trans
    (Subgroup.quotientEquivOfEq (by
      rw [show SubgroupQuotient.basepointFiber p H =
        ⟨SubgroupQuotient.basepoint p H, by
          simpa only [Set.mem_preimage, Set.mem_singleton_iff] using
            subgroupQuotientProj_basepoint p H⟩ from
        Subtype.ext (SubgroupQuotient.basepointFiber_coe p H)]
      exact range_mapOfEq_subgroupQuotientProj p H))

/-- Taking the endpoint of a lifted based loop gives the corresponding
coset in the actual limiting fibre. -/
theorem limitingCoverFiberEquiv_apply_monodromy (p : P) (H : Subgroup (FundamentalGroup P p))
    (g : FundamentalGroup P p) :
    limitingCoverFiberEquiv p H ((isCoveringMap_subgroupQuotientProj p H).monodromy g.toPath
      (SubgroupQuotient.basepointFiber p H)) = QuotientGroup.mk g := by
  rw [← IsCoveringMap.fiberEquivQuotientRange_symm_apply_mk (isCoveringMap_subgroupQuotientProj p H)
    (SubgroupQuotient.basepointFiber p H) g]
  simp only [limitingCoverFiberEquiv, Equiv.trans_apply, Equiv.apply_symm_apply,
    Subgroup.quotientEquivOfEq_mk]

/-- The loop names agree on the cover precisely when their comparison loop
belongs to the subgroup recovered from the stabilised tests. -/
theorem limitingCover_monodromy_eq_iff (p : P) (H : Subgroup (FundamentalGroup P p))
    (g h : FundamentalGroup P p) :
    (isCoveringMap_subgroupQuotientProj p H).monodromy g.toPath (SubgroupQuotient.basepointFiber p H) =
      (isCoveringMap_subgroupQuotientProj p H).monodromy h.toPath (SubgroupQuotient.basepointFiber p H) ↔
      g⁻¹ * h ∈ H := by
  rw [← (limitingCoverFiberEquiv p H).injective.eq_iff, limitingCoverFiberEquiv_apply_monodromy,
    limitingCoverFiberEquiv_apply_monodromy, QuotientGroup.eq]

end Thurston
