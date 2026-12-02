module

public import Thurston.Topology.DiscLift
public import Thurston.MS.LocalInverse

@[expose] public section

/-! # Holomorphic lifts through an unbranched covering -/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

variable {E B X : Type*}
  [TopologicalSpace E] [ChartedSpace ℂ E] [IsManifold 𝓘(ℂ) ω E]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ω B]
  [TopologicalSpace X] [ChartedSpace ℂ X]
  {p : E → B}

/-- A continuous lift of a holomorphic map through a holomorphic covering is
holomorphic, by taking a local inverse of the covering at its lifted value. -/
theorem mdifferentiableAt_of_covering_lift (hp : IsCoveringMap p)
    (hpd : ∀ e, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) p e)
    {g : X → E} {f : X → B} {x : X} (hg : ContinuousAt g x)
    (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x)
    (h : p ∘ g =ᶠ[𝓝 x] f) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g x := by
  obtain ⟨e, he, hpe⟩ := hp.isLocalHomeomorph (g x)
  have hinj : ∃ U ∈ 𝓝 (g x), InjOn p U :=
    ⟨e.source, e.open_source.mem_nhds he, hpe ▸ e.injOn⟩
  obtain ⟨s, hsd, hsp, -⟩ := MS.exists_holomorphic_localInverse
    (Eventually.of_forall hpd) hinj
  have hsd' : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) s (f x) :=
    h.self_of_nhds ▸ hsd.self_of_nhds
  refine (hsd'.comp x hf).congr_of_eventuallyEq ?_
  filter_upwards [h, hg.eventually hsp] with w hw hsw
  exact hsw.symm.trans (congrArg s hw)

/-- A holomorphic map from a simply connected chart lifts through any chosen
point of the fibre. The based lift is unique among continuous lifts. -/
theorem exists_holomorphic_covering_lift [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] (hp : IsCoveringMap p)
    (hpd : ∀ e, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) p e)
    (f : C(X, B)) (hf : ∀ x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x)
    (x₀ : X) (e₀ : E) (he₀ : p e₀ = f x₀) :
    ∃ g : C(X, E), g x₀ = e₀ ∧ p ∘ g = f ∧
      (∀ x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g x) ∧
      ∀ g' : C(X, E), g' x₀ = e₀ → p ∘ g' = f → g' = g := by
  obtain ⟨g, ⟨h₀, hg⟩, huniq⟩ := hp.existsUnique_continuousMap_lifts f x₀ e₀ he₀
  refine ⟨g, h₀, hg, fun x => ?_, fun g' h'₀ hg' => huniq g' ⟨h'₀, hg'⟩⟩
  exact mdifferentiableAt_of_covering_lift hp hpd g.continuous.continuousAt (hf x)
    (Eventually.of_forall (congrFun hg))

end Thurston
