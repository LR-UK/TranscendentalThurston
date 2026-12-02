module

public import Thurston.Levy.MeromorphicQuadraticQuotient
public import Thurston.Levy.PunctureFillingInterior

@[expose] public section

/-! # Transporting a normalized meromorphic function through an open embedding -/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

variable {V X : Type*} [TopologicalSpace V] [ChartedSpace ℂ V]
  [IsManifold 𝓘(ℂ) ω V] [TopologicalSpace X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X]

/-- A holomorphic open embedding has a total inverse whose restriction
to its image is holomorphic. The chosen values away from the image
are irrelevant. -/
theorem exists_holomorphic_open_embedding_inverse [Nonempty V]
    {G : V → X} (hG : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G)
    (hE : IsOpenEmbedding G) :
    ∃ g : X → V, LeftInverse g G ∧
      ∀ x ∈ range G, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g x := by
  let g := invFun G
  have hg : LeftInverse g G := leftInverse_invFun hE.injective
  refine ⟨g, hg, ?_⟩
  rintro _ ⟨v, rfl⟩
  obtain ⟨s, hs, _, hs'⟩ := MS.exists_holomorphic_localInverse (u := v)
    (Eventually.of_forall hG) ⟨univ, univ_mem, hE.injective.injOn⟩
  refine hs.self_of_nhds.congr_of_eventuallyEq ?_
  filter_upwards [hs'] with x hx
  exact (congrArg g hx).symm.trans (hg (s x))

end Thurston
