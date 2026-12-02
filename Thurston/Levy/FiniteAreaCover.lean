module

public import Thurston.Teichmuller.InfiniteSheets
public import Thurston.Teichmuller.PullbackArea

@[expose] public section

/-! # The continuing component cover has finite degree when it carries mass -/

open Set Function Topology LiZhongQC
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

variable {Y X : Type*} [TopologicalSpace Y] [SecondCountableTopology Y] [ChartedSpace ℂ Y]
  [IsManifold 𝓘(ℂ) ω Y] [TopologicalSpace X] [T2Space X] [ConnectedSpace X] [LocallyConnectedSpace X]
  [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

/-- A nonzero positive multiple of the covering pullback of a holomorphic
differential can have finite area only if the covering has finite fibres. -/
theorem finite_fibre_of_finite_area_liftQD {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q) (hq0 : q ≠ 0)
    {r : Y → ℂ → ℂ} (hr : IsHolQuadDiff r) (hfin : quadDiffNorm r ≠ ⊤)
    {G : Y → X} {V : Set Y} (hV : IsOpen V) (hcov : IsCoveringMap (fun y : V => G y))
    (hG : ∀ y ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G y) {a : ℝ} (ha : 0 < a)
    (hrel : ∀ p ∈ V, ∀ z ∈ pbDom G V p, r p z = a * pbQD q G p z)
    (x : X) : Finite ((fun y : V => G y) ⁻¹' {x}) := by
  let p : V → X := fun y => G y
  let F := p ⁻¹' {x}
  by_contra h
  letI : Infinite F := not_finite_iff_infinite.1 h
  obtain ⟨D, hDo, _, hxD, sh, hsh, hdisj⟩ := IsCoveringMap.exists_sheets hcov x
  apply hfin
  refine quadDiffNorm_eq_top_of_sheets' hq hq0 hr hV
    (fun y hy => (hG y hy).continuousAt.continuousWithinAt) hG ha hrel hDo ⟨x, hxD⟩ ?_
  intro m
  let e : Fin m → F := fun i => Infinite.natEmbedding F i.1
  have hei : Injective e := fun i j he => Fin.ext ((Infinite.natEmbedding F).injective he)
  have he i : p (e i).1 = x := (e i).2
  let Ω (i : Fin m) : Set Y := Subtype.val '' sh (e i).1
  refine ⟨Ω, ?_, ?_⟩
  · intro i
    obtain ⟨ho, -, -, hi, himg⟩ := hsh (e i).1 (he i)
    refine ⟨hV.isOpenMap_subtype_val _ ho, ?_, ?_, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact y.2
    · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv
      exact congrArg Subtype.val (hi hu hv huv)
    · change G '' (Subtype.val '' sh (e i).1) = D
      rw [← image_comp]
      exact himg
  · intro i j hij
    have hne : (e i).1 ≠ (e j).1 := fun h => hij (hei (Subtype.ext h))
    have h := hdisj (e i).1 (e j).1 (he i) (he j) hne
    change Disjoint (Ω i) (Ω j)
    rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, he⟩
    exact Set.disjoint_left.1 h hu (Subtype.ext he ▸ hv)

end Thurston
