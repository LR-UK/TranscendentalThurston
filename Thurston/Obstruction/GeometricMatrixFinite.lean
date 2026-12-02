module

public import Thurston.Obstruction.AnnularLiftBound
public import Thurston.Obstruction.GeometricMatrix
public import Thurston.PartialMap.PeripheralIterateLift

@[expose] public section

/-! # Finiteness of each genuine geometric Thurston matrix entry -/

open Set Function SurfaceDynamics LiZhongQC
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

variable {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℂ) ω S] {A : Finset S} {f : LocalMap S}

/-- A positive modulus class has an embedded conformal annulus with that core. -/
theorem exists_annulus_of_curveMod_ne_zero {β : C(Circle, puncturedOpens A)}
    (hβ : curveMod β ≠ 0) : ∃ E : ConfAnnulus (puncturedOpens A), E.HasCore β := by
  by_contra! h
  apply hβ
  apply nonpos_iff_eq_zero.1
  exact iSup₂_le fun D hD => (h D hD).elim

/-- At every fixed depth the reciprocal-degree sum of lifts in a specified
essential nonperipheral class is finite. The same argument covers any depth. -/
theorem tsum_inv_degree_geometricLiftsInClass_lt_top
    (hf : Continuous f.map) (hfd : ∀ x ∈ f.source, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f.totalize x)
    (hsing : f.singularValues ⊆ (A : Set S))
    (hA : ∀ x : f.source, (x : S) ∈ (A : Set S) → f.map x ∈ (A : Set S))
    {π : ℂ → S} (hπ : MS.IsHoloDiscCover (A : Set S) π)
    (k : ℕ) (α β : CurveRep A) (hβ : curveMod β.loop ≠ 0) :
    (∑' L : GeometricLiftsInClass hA k α β, ((L.1.choose.degree : ℕ) : ℝ≥0∞)⁻¹) < ⊤ := by
  obtain ⟨D, hD⟩ := exists_annulus_of_curveMod_ne_zero hβ
  have ho : IsOpen (f.regularIterateDomain (A : Set S) k) :=
    (f.continuousOn_totalize_iterate hf k).isOpen_inter_preimage
      (f.isOpen_iterateDomain hf k) A.finite_toSet.isClosed.isOpen_compl
  let V : TopologicalSpace.Opens S := ⟨f.regularIterateDomain (A : Set S) k, ho⟩
  let p : V → puncturedOpens A := f.regularIterateMap (A : Set S) k
  let J : C(V, puncturedOpens A) := regularDomainInclusion hA k
  have hcov : IsCoveringMap p := f.isCoveringMap_regularIterateMap A.finite_toSet hf hsing hA k
  have hval (z : V) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun y : V => (y : S)) z :=
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  have hpd (z : V) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) p z :=
    mdifferentiableAt_of_val' ((mdifferentiableAt_totalize_iterate hfd k z z.2.1).comp z (hval z))
  have hJd (z : V) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) J z := mdifferentiableAt_of_val' (hval z)
  refine tsum_inv_degree_lt_top_of_target_annulus hcov hpd hπ J ?_ hJd α β.simple D hD
  exact inclusion_injective (f.regularIterateDomain_subset_compl hA k)

end Thurston
