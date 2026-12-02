module

public import Thurston.Topology.PeripheralDisc
public import Thurston.Topology.PlaneCoverDisc

@[expose] public section

/-! # Peripheral discs when forgetting a mark gives a parabolic cover -/

open Set Function Metric Topology
noncomputable section

namespace Thurston

/-- The disc of a peripheral simple loop meets no mark other than the
one it is peripheral about. Only a topological plane universal cover
after forgetting the mark is required. -/
theorem exists_disc_of_peripheral_of_plane_cover
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    {A : Set X} {a : X} (hA : IsClosed (A \ {a}))
    {π : ℂ → ((A \ {a})ᶜ : Set X)} (hπ : IsCoveringMap π) (hsurj : Surjective π)
    (γ : C(Circle, (Aᶜ : Set X))) (hs : IsSimpleLoop γ)
    (hper : ∀ U ∈ 𝓝 a, ∃ γ' : C(Circle, (Aᶜ : Set X)),
      γ'.Homotopic γ ∧ ∀ t, (γ' t : X) ∈ U) :
    ∃ Φ : ℂ → X, Continuous Φ ∧ InjOn Φ (closedBall 0 1) ∧
      IsLocalHomeomorph Φ ∧ IsOpen (Φ '' ball 0 1) ∧ Φ '' sphere 0 1 = range (fun t => (γ t : X)) ∧
      ∀ z, Φ z ∈ A → Φ z = a := by
  have hsub : (Aᶜ : Set X) ⊆ (A \ {a})ᶜ := compl_subset_compl.2 sdiff_subset
  let ι : C((Aᶜ : Set X), ((A \ {a})ᶜ : Set X)) := ContinuousMap.inclusion hsub
  have hi : Injective (ι.comp γ) := (inclusion_injective hsub).comp hs
  have hnull : (ι.comp γ).Nullhomotopic :=
    nullhomotopic_after_forgetting_peripheral_mark hA γ hper
  obtain ⟨F, -, hFc, hFi, hFl, hFo, hS, -, -⟩ :=
    exists_embedded_disc_of_plane_cover hπ hsurj (ι.comp γ) hi hnull
  let Φ : ℂ → X := Subtype.val ∘ F
  refine ⟨Φ, continuous_subtype_val.comp hFc, Subtype.val_injective.comp_injOn hFi,
    hA.isOpen_compl.isOpenEmbedding_subtypeVal.isLocalHomeomorph.comp hFl, ?_, ?_, ?_⟩
  · change IsOpen ((Subtype.val ∘ F) '' ball (0 : ℂ) 1)
    have he : (Subtype.val ∘ F) '' ball (0 : ℂ) 1 = Subtype.val '' (F '' ball (0 : ℂ) 1) :=
      (Set.image_image _ F _).symm
    rw [he]
    exact hA.isOpen_compl.isOpenMap_subtype_val _ hFo
  · change (Subtype.val ∘ F) '' sphere (0 : ℂ) 1 = _
    calc
      _ = Subtype.val '' (F '' sphere (0 : ℂ) 1) := (Set.image_image _ F _).symm
      _ = Subtype.val '' range (ι.comp γ) := by rw [hS]
      _ = _ := (range_comp _ _).symm
  · intro z hz
    by_contra h
    exact (F z).2 ⟨hz, h⟩

end Thurston
