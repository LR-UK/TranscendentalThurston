module

public import Thurston.Teichmuller.LZBridge2
public import Thurston.MS.TopologicalPlaneCover
public import LiZhongQC.Lemmas.LowGenusQC

@[expose] public section

/-! # Plane universal covers after forgetting a mark -/

open Set Function Topology SurfaceDynamics LiZhongQC
open scoped Manifold ContDiff

namespace Thurston

/-- A compact nonexceptional marked surface, excluding the separately
treated three-marked sphere, still has a topological plane universal
cover when a single mark is forgotten. The once-marked torus gives
the plane lattice cover. All other cases follow from disc uniformisation. -/
theorem exists_plane_covers_of_erase_mark
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X]
    [ConnectedSpace X] [CompactSpace X] [IsManifold 𝓘(ℂ) ω X]
    (A : Finset X) {g : ℕ} (hg : HasGenus X g) (hex : ¬ IsExceptionalType g A.card 0)
    (hthree : ¬ (g = 0 ∧ A.card = 3)) :
    ∀ a ∈ A, ∃ π : ℂ → (((A : Set X) \ {a})ᶜ : Set X), IsCoveringMap π ∧ Surjective π := by
  classical
  intro a ha
  let B := A.erase a
  have hB : (B : Set X) = (A : Set X) \ {a} := Finset.coe_erase a A
  have hcard : B.card + 1 = A.card := Finset.card_erase_add_one ha
  rw [← hB]
  by_cases htorus : g = 1 ∧ B.card = 0
  · have he : B = ∅ := Finset.card_eq_zero.1 htorus.2
    obtain ⟨L, p, hp, -, hpS, -⟩ := s24q_torus_cover (htorus.1 ▸ hg)
    have hE : ((B : Set X)ᶜ : Set X) = univ := by simp [he]
    let e : X ≃ₜ ((B : Set X)ᶜ : Set X) :=
      (Homeomorph.Set.univ X).symm.trans (Homeomorph.setCongr hE.symm)
    exact ⟨e ∘ p, hp.homeomorph_comp e, e.surjective.comp hpS⟩
  · have hBex : ¬ IsExceptionalType g B.card 0 := by
      simp [IsExceptionalType, -Finset.card_eq_zero] at hex ⊢
      omega
    obtain ⟨p, hp⟩ := exists_isHoloDiscCover_punctured (X := LZBridge.closedRS X)
      B hg rfl hBex
    exact hp.exists_topological_plane_cover

end Thurston
