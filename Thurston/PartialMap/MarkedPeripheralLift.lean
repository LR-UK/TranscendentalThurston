module

public import Thurston.Cylinder.MarkedGeometricLifts
public import Thurston.PartialMap.PeripheralIterateLift

@[expose] public section

/-! # Essentiality for regular lifts in the marked pullback structures -/

open Set Filter Topology Function SurfaceDynamics LiZhongQC
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  {f : LocalMap S} {A : Finset S}

/-- A marking carries a peripheral loop of the original surface to a
peripheral loop of the marked surface. -/
theorem isPeripheralLoop_puncturedMarking (m : MarkedStructure S) {β : C(Circle, puncturedOpens A)}
    (hβ : IsPeripheralLoop A β) :
    IsPeripheralLoop (m.markImage A) ((m.puncturedMarking A : C(_, _)).comp β) := by
  classical
  obtain ⟨a, ha, h⟩ := hβ
  refine ⟨m.marking a, Finset.mem_image.2 ⟨a, ha, rfl⟩, fun W hW => ?_⟩
  have hpre : m.marking ⁻¹' W ∈ 𝓝 a := m.marking.continuous.continuousAt.preimage_mem_nhds hW
  obtain ⟨b, hb, hsub⟩ := h _ hpre
  let U : C(puncturedOpens A, puncturedOpens (m.markImage A)) := m.puncturedMarking A
  exact ⟨U.comp b, (ContinuousMap.Homotopic.refl U).comp hb, fun t => hsub t⟩

/-- A lift of a trivial or peripheral class stays trivial or peripheral in
the original marking. The analytic disc filling takes place in the actual
marked pullback structures. -/
theorem not_essential_or_peripheral_of_regularIterateLift_of_markedChain
    (hf : Continuous f.map) (hsing : f.singularValues ⊆ (A : Set S))
    (hA : ∀ x : f.source, (x : S) ∈ (A : Set S) → f.map x ∈ (A : Set S))
    {M : ℕ → MarkedStructure S} {k : ℕ} (hc : IsPullbackChain f M k)
    (p₀ : puncturedOpens ((M 0).markImage A))
    {π : ℂ → (M k).carrier} (hπ : MS.IsHoloDiscCover ((M k).markImage A : Set _) π)
    {β : C(Circle, puncturedOpens A)}
    (L : ClosedCircleLift (f.regularIterateMap (A : Set S) k) β)
    (hβ : ¬ IsEssentialLoop β ∨ IsPeripheralLoop A β) :
    ¬ IsEssentialLoop ((regularDomainInclusion hA k).comp L.loop) ∨
      IsPeripheralLoop A ((regularDomainInclusion hA k).comp L.loop) := by
  have hcovP := f.isCoveringMap_regularIterateMap A.finite_toSet hf hsing hA k
  rcases hβ with hn | hper
  · exact Or.inl (not_essential_of_lift_of_not_essential hcovP (regularDomainInclusion hA k)
      (circlePower (L.degree : ℤ)) (funext L.projection) hn)
  let U := (M 0).puncturedMarking A
  let V : TopologicalSpace.Opens (M k).carrier :=
    ⟨compDomain f (A : Set S) M k, isOpen_compDomain hf A.finite_toSet.isClosed M k⟩
  let T : f.regularIterateDomain (A : Set S) k ≃ₜ V := markedRegularIterateEquiv (A : Set S) M k
  let G := compMapU f M k (puncturedOpens ((M 0).markImage A)) p₀
  let p : V → puncturedOpens ((M 0).markImage A) := fun z => G z
  let hV := compDomain_subset_markedPunctured hA M k
  let J : C(V, puncturedOpens ((M k).markImage A)) := ⟨inclusion hV, continuous_inclusion hV⟩
  have hUT : p ∘ T = U ∘ f.regularIterateMap (A : Set S) k := by
    funext z
    apply Subtype.ext
    change (G (T z) : (M 0).carrier) = (M 0).marking (f.totalize^[k] (z : S))
    rw [compMapU_val (compMap_mem_markedPunctured M k (T z).2)]
    change compMap f M k ((M k).marking (z : S)) = _
    simp [compMap]
  have heq : p = U ∘ f.regularIterateMap (A : Set S) k ∘ T.symm := by
    funext z
    have e := congrFun hUT (T.symm z)
    change p (T (T.symm z)) = (U ∘ f.regularIterateMap (A : Set S) k ∘ T.symm) z at e
    rwa [T.apply_symm_apply] at e
  have hcov : IsCoveringMap p := by
    rw [heq]
    exact (hcovP.comp_homeomorph T.symm).homeomorph_comp U
  have hval (z : V) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun y : V => (y : (M k).carrier)) z :=
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  have hp (z : V) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) p z :=
    (mdifferentiableAt_compMapU hc p₀ z.2.1 (compMap_mem_markedPunctured M k z.2)).comp z (hval z)
  have hJ (z : V) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) J z := mdifferentiableAt_of_val' (hval z)
  let L' := L.mapHomeomorph T U hUT
  obtain ⟨a, ha, hper'⟩ := isPeripheralLoop_puncturedMarking (M 0) hper
  haveI : T2Space (M 0).carrier := (M 0).marking.t2Space
  obtain ⟨B, W, hB, hW, hBW, κh, κ, hκ, hκd⟩ := exists_marked_punctured_chart ha
  obtain ⟨b, ⟨H⟩, hb⟩ := hper' B hB
  have hres := not_essential_or_peripheral_of_lift_into_punctured_chart hπ hcov hp J
    (inclusion_injective hV) hJ hW κh hκ hκd L' H.symm (fun t => hBW (b t) (hb t))
  let γ : C(Circle, puncturedOpens A) := (regularDomainInclusion hA k).comp L.loop
  let m : C(puncturedOpens A, puncturedOpens ((M k).markImage A)) := (M k).puncturedMarking A
  have hloop : J.comp L'.loop = m.comp γ := by
    ext t
    rfl
  rw [hloop] at hres
  refine hres.imp (fun hne he => hne (isEssentialLoop_comp_homeomorph ((M k).puncturedMarking A) he)) ?_
  intro hp
  by_contra hnp
  exact not_isPeripheralLoop_puncturedMarking (M k) hnp hp

end Thurston
