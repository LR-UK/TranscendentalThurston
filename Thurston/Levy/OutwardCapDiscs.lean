module

public import Thurston.Topology.PeripheralPlaneCover
public import Thurston.Levy.CapComplementTopology

@[expose] public section

/-! # The discs bounded by candidate inessential cap circles -/

open Set Filter Topology Metric

noncomputable section

namespace Thurston

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  {A : Set X}

/-- An inessential or peripheral simple boundary circle bounds a closed
disc with at most one mark. The peripheral case uses the topological
plane cover of the complement of the other marks. -/
theorem exists_disc_at_most_one_mark_of_inessential_or_peripheral
    (hA : A.Finite) {π : ℂ → (Aᶜ : Set X)} (hπ : IsCoveringMap π) (hπsurj : Function.Surjective π)
    (hremove : ∀ a ∈ A, ∃ p : ℂ → ((A \ {a})ᶜ : Set X), IsCoveringMap p ∧ Function.Surjective p)
    (γ : C(Circle, (Aᶜ : Set X))) (hγ : IsSimpleLoop γ)
    (hbad : ¬ IsEssentialLoop γ ∨ ∃ a ∈ A, ∀ U ∈ 𝓝 a,
      ∃ γ' : C(Circle, (Aᶜ : Set X)), γ'.Homotopic γ ∧ ∀ t, (γ' t : X) ∈ U) :
    ∃ (e : ℂ → X) (marks : Finset X), Continuous e ∧ InjOn e (closedBall 0 1) ∧
      IsLocalHomeomorph e ∧ IsOpen (e '' ball 0 1) ∧ e '' sphere 0 1 = range (fun t => (γ t : X)) ∧
      marks.card ≤ 1 ∧ e '' closedBall 0 1 ∩ A ⊆ (marks : Set X) := by
  classical
  by_cases he : IsEssentialLoop γ
  · obtain ⟨a, ha, hper⟩ := hbad.resolve_left (not_not_intro he)
    obtain ⟨p, hp, hpS⟩ := hremove a ha
    obtain ⟨e, hec, hei, hel, heo, hes, hmarks⟩ :=
      exists_disc_of_peripheral_of_plane_cover (hA.sdiff.isClosed) hp hpS γ hγ hper
    refine ⟨e, {a}, hec, hei, hel, heo, hes, by simp, ?_⟩
    rintro x ⟨⟨z, hz, rfl⟩, hzA⟩
    simpa using hmarks z hzA
  · obtain ⟨e, -, hec, hei, hel, heo, hes, -, -⟩ :=
      exists_embedded_disc_of_plane_cover hπ hπsurj γ hγ (by
        by_contra h
        exact he fun y hy => h ⟨y, hy⟩)
    have ho := hA.isClosed.isOpen_compl
    refine ⟨Subtype.val ∘ e, ∅, continuous_subtype_val.comp hec,
      Subtype.val_injective.comp_injOn hei, ho.isOpenEmbedding_subtypeVal.isLocalHomeomorph.comp hel,
      ?_, ?_, by simp, ?_⟩
    · have hEq : (Subtype.val ∘ e) '' ball (0 : ℂ) 1 = Subtype.val '' (e '' ball (0 : ℂ) 1) :=
        (Set.image_image _ e _).symm
      rw [hEq]
      exact ho.isOpenMap_subtype_val _ heo
    · calc
        _ = Subtype.val '' (e '' sphere 0 1) := (Set.image_image _ e _).symm
        _ = _ := by rw [hes, ← Set.range_comp]; rfl
    · rintro x ⟨⟨z, hz, rfl⟩, hzA⟩
      exact ((e z).2 hzA).elim

/-- If the bordered core is contained in no disc with at most one mark,
the discs bounded by trivial or peripheral cap circles are on the
outward side. They are pairwise disjoint. -/
theorem exists_pairwise_disjoint_outward_cap_discs
    {I : Type*} (K : Set X) (hK : IsPreconnected (interior K))
    (hKcl : K ⊆ closure (interior K))
    (hNoSmallDisc : ∀ e : ℂ → X, IsLocalHomeomorph e → InjOn e (closedBall 0 1) →
      ∀ marks : Finset X, marks.card ≤ 1 → e '' closedBall 0 1 ∩ A ⊆ (marks : Set X) →
      ¬ K ⊆ e '' closedBall 0 1)
    (hA : A.Finite) {π : ℂ → (Aᶜ : Set X)} (hπ : IsCoveringMap π) (hπsurj : Function.Surjective π)
    (hremove : ∀ a ∈ A, ∃ p : ℂ → ((A \ {a})ᶜ : Set X), IsCoveringMap p ∧ Function.Surjective p)
    (γ : I → C(Circle, (Aᶜ : Set X))) (hγ : ∀ i, IsSimpleLoop (γ i))
    (hboundary : ∀ i, range (fun t => (γ i t : X)) ⊆ frontier K)
    (hKclosed : IsClosed K)
    (hsep : Pairwise fun i j => Disjoint (range (fun t => (γ i t : X))) (range (fun t => (γ j t : X))))
    (hbad : ∀ i, ¬ IsEssentialLoop (γ i) ∨ ∃ a ∈ A, ∀ U ∈ 𝓝 a,
      ∃ γ' : C(Circle, (Aᶜ : Set X)), γ'.Homotopic (γ i) ∧ ∀ t, (γ' t : X) ∈ U) :
    ∃ (e : I → ℂ → X) (marks : I → Finset X),
      (∀ i, Continuous (e i) ∧ InjOn (e i) (closedBall 0 1) ∧
        IsLocalHomeomorph (e i) ∧ IsOpen (e i '' ball 0 1) ∧ e i '' sphere 0 1 = range (fun t => (γ i t : X)) ∧
        (marks i).card ≤ 1 ∧ e i '' closedBall 0 1 ∩ A ⊆ (marks i : Set X)) ∧
      (∀ i, Disjoint (e i '' ball 0 1) K) ∧
      Pairwise fun i j => Disjoint (e i '' ball 0 1) (e j '' ball 0 1) := by
  classical
  choose e marks he hE hlocal hO hcircle hcard hmarks using fun i =>
    exists_disc_at_most_one_mark_of_inessential_or_peripheral hA hπ hπsurj hremove (γ i) (hγ i) (hbad i)
  let D (i : I) := e i '' ball (0 : ℂ) 1
  have hdisc i := closure_frontier_embedded_disc (he i) (hE i) (hO i)
  have hf (i : I) : frontier (D i) = range (fun t => (γ i t : X)) :=
    (hdisc i).2.trans (hcircle i)
  have hout (i : I) : Disjoint (D i) K := by
    apply disjoint_outward_cap_of_not_subset_closure (hO i) hK hKcl
    · rw [hf]
      exact hboundary i
    · rw [(hdisc i).1]
      exact hNoSmallDisc (e i) (hlocal i) (hE i) (marks i) (hcard i) (hmarks i)
  refine ⟨e, marks, fun i => ⟨he i, hE i, hlocal i, hO i, hcircle i, hcard i, hmarks i⟩, hout, ?_⟩
  apply pairwise_disjoint_outward_caps K D hO
    (fun i => (convex_ball (0 : ℂ) 1).isPreconnected.image (e i) (he i).continuousOn) hout
  · intro i
    rw [hf]
    exact (hboundary i).trans (frontier_subset_closure.trans hKclosed.closure_eq.subset)
  · intro i
    rw [hf]
    exact range_nonempty _
  · intro i j hij
    rw [hf i, hf j]
    exact hsep hij

end Thurston
