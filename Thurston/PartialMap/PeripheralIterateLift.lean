module

public import Thurston.PartialMap.PeripheralLift
public import Thurston.PartialMap.LiftEssentiality
public import Thurston.PartialMap.DescendantIntersection
public import Thurston.Topology.MarkedPuncturedChart
public import Thurston.Cylinder.CompMapU

@[expose] public section

/-! # Essentiality descends along an actual regular iterate -/

open Set Filter Topology Function SurfaceDynamics LiZhongQC
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

variable {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℂ) ω S] {f : LocalMap S} {A : Finset S}

/-- On the domain of an iterate a holomorphic partial map has holomorphic endpoint map. -/
theorem mdifferentiableAt_totalize_iterate
    (hf : ∀ x ∈ f.source, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f.totalize x) (k : ℕ) :
    ∀ x ∈ f.iterateDomain k, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (f.totalize^[k]) x := by
  induction k with
  | zero =>
    intro x _
    exact mdifferentiableAt_id
  | succ k ih =>
    intro x hx
    obtain ⟨hx, hx'⟩ := f.mem_iterateDomain_succ.1 hx
    rw [Function.iterate_succ]
    exact (ih _ hx').comp x (hf x hx)

/-- A closed lift of an inessential or peripheral class cannot become essential
and nonperipheral in the original marked surface. -/
theorem not_essential_or_peripheral_of_regularIterateLift
    (hf : Continuous f.map) (hfd : ∀ x ∈ f.source, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f.totalize x)
    (hsing : f.singularValues ⊆ (A : Set S))
    (hA : ∀ x : f.source, (x : S) ∈ (A : Set S) → f.map x ∈ (A : Set S)) (k : ℕ)
    {π : ℂ → S} (hπ : MS.IsHoloDiscCover (A : Set S) π)
    {β : C(Circle, puncturedOpens A)}
    (L : ClosedCircleLift (f.regularIterateMap (A : Set S) k) β)
    (hβ : ¬ IsEssentialLoop β ∨ IsPeripheralLoop A β) :
    ¬ IsEssentialLoop ((regularDomainInclusion hA k).comp L.loop) ∨
      IsPeripheralLoop A ((regularDomainInclusion hA k).comp L.loop) := by
  have hcov := f.isCoveringMap_regularIterateMap A.finite_toSet hf hsing hA k
  rcases hβ with hn | ⟨a, ha, hper⟩
  · exact Or.inl (not_essential_of_lift_of_not_essential hcov (regularDomainInclusion hA k)
      (circlePower (L.degree : ℤ)) (funext L.projection) hn)
  · obtain ⟨U, W, hU, hW, hUW, κh, κ, hκ, hκd⟩ := exists_marked_punctured_chart ha
    obtain ⟨b, ⟨H⟩, hb⟩ := hper U hU
    have ho : IsOpen (f.regularIterateDomain (A : Set S) k) :=
      (f.continuousOn_totalize_iterate hf k).isOpen_inter_preimage
        (f.isOpen_iterateDomain hf k) A.finite_toSet.isClosed.isOpen_compl
    let V : TopologicalSpace.Opens S := ⟨f.regularIterateDomain (A : Set S) k, ho⟩
    let p : V → puncturedOpens A := f.regularIterateMap (A : Set S) k
    let J : C(V, puncturedOpens A) := regularDomainInclusion hA k
    have hval (z : V) :
        MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun y : V => (y : S)) z :=
      (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
    have hpd (z : V) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) p z :=
      mdifferentiableAt_of_val' ((mdifferentiableAt_totalize_iterate hfd k z z.2.1).comp z (hval z))
    have hJd (z : V) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) J z :=
      mdifferentiableAt_of_val' (hval z)
    have hp : IsCoveringMap p := hcov
    let L' : ClosedCircleLift p β := L
    exact not_essential_or_peripheral_of_lift_into_punctured_chart hπ hp hpd J
      (inclusion_injective (f.regularIterateDomain_subset_compl hA k)) hJd
      hW κh hκ hκd L' H.symm (fun t => hUW (b t) (hb t))

end Thurston
