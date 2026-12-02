module

public import Thurston.Levy.LimitingCover
public import Thurston.Levy.StabilisedCoverChain
public import Thurston.PartialMap.RegularIterateTower
public import Thurston.Analysis.PuncturedRayCoverings

@[expose] public section

/-! # Limiting cover subgroups of the actual marked iterates -/

open Set Filter Function Topology LiZhongQC SurfaceDynamics
open scoped Manifold ContDiff
noncomputable section

namespace Thurston

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {f : LocalMap S} {A : Finset S}

/-- Write the regular endpoint covering in the current base marking. -/
def markedRegularIterateProjection (m : MarkedStructure S) (j : ℕ) :
    f.regularIterateDomain (A : Set S) j → puncturedOpens (m.markImage A) :=
  m.puncturedMarking A ∘ f.regularIterateMap (A : Set S) j

/-- A chosen deepest point determines compatible marked fibres at every
earlier level. Closed-lift tests for these actual regular iterates
stabilise together on one subsequence. -/
theorem exists_stabilising_actual_iterate_cover_subgroups
    (hf : Continuous f.map) (hsing : f.singularValues ⊆ (A : Set S))
    (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    (m : ℕ → MarkedStructure S) (k : ℕ)
    {B : Type*} [TopologicalSpace B] {b : B} [Countable (FundamentalGroup B b)]
    (K : ℕ → Set B) (hK : ∀ L : Set B, IsCompact L → ∀ᶠ n in atTop, L ⊆ K n)
    (ψ : ∀ n, C(K n, puncturedOpens ((m n).markImage A))) (hb : ∀ n, b ∈ K n)
    (e : ∀ n, (markedRegularIterateProjection (f := f) (A := A) (m n) k) ⁻¹' {ψ n ⟨b, hb n⟩}) :
    ∃ (σ : ℕ → ℕ) (H : Set.Iic k → Subgroup (FundamentalGroup B b)), StrictMono σ ∧ Antitone H ∧ H ⟨0, Nat.zero_le k⟩ = ⊤ ∧
      ∀ (j : Set.Iic k) g, ∀ᶠ n in atTop,
        ∃ (pj : IsCoveringMap (markedRegularIterateProjection (f := f) (A := A) (m (σ n)) j))
          (ej : (markedRegularIterateProjection (f := f) (A := A) (m (σ n)) j) ⁻¹' {ψ (σ n) ⟨b, hb (σ n)⟩}),
          (ej : f.regularIterateDomain (A : Set S) j) =
            f.regularIterateBetween (A : Set S) j.2 (e (σ n)) ∧
          (pj.monodromy (placedLoopClass K ψ hb (σ n) g).toPath ej = ej ↔ g ∈ H j) := by
  let J := Set.Iic k
  let p (n : ℕ) (j : J) := markedRegularIterateProjection (f := f) (A := A) (m n) j
  have hp (n : ℕ) (j : J) : IsCoveringMap (p n j) :=
    (f.isCoveringMap_regularIterateMap A.finite_toSet hf hsing hA j).homeomorph_comp ((m n).puncturedMarking A)
  let P (n : ℕ) (i j : J) (h : i ≤ j) :
      C(f.regularIterateDomain (A : Set S) j, f.regularIterateDomain (A : Set S) i) :=
    ⟨f.regularIterateBetween (A : Set S) h,
      (f.isCoveringMap_regularIterateBetween (A : Set S) A.finite_toSet hf hsing hA h).continuous⟩
  have hpP (n : ℕ) (i j : J) (h : i ≤ j) : p n i ∘ (P n i j h) = p n j := by
    funext z
    exact congrArg (fun y : ↥((A : Set S)ᶜ) => (m n).puncturedMarking A y)
      (congrFun (f.regularIterateMap_between (A : Set S) h) z)
  let x (n : ℕ) (j : J) : p n j ⁻¹' {ψ n ⟨b, hb n⟩} :=
    ⟨f.regularIterateBetween (A : Set S) j.2 (e n), by
      have h := congrArg (fun y : ↥((A : Set S)ᶜ) => (m n).puncturedMarking A y)
        (congrFun (f.regularIterateMap_between (A : Set S) j.2) (e n))
      exact h.trans (e n).2⟩
  have hxP (n : ℕ) (i j : J) (h : i ≤ j) :
      P n i j h (x n j : f.regularIterateDomain (A : Set S) j) = x n i :=
    congrFun (f.regularIterateBetween_comp (A : Set S) h j.2) (e n)
  obtain ⟨σ, H, hσ, hH, hlim⟩ :=
    exists_stabilising_subsequence_of_placed_coverings K hK ψ hb p hp x
      (fun n {i j} h => P n i j h) hpP hxP
  refine ⟨σ, H, hσ, hH, ?_, fun j g => ?_⟩
  · apply top_unique
    intro g _
    obtain ⟨n, hn⟩ := (hlim ⟨0, Nat.zero_le k⟩ g).exists
    apply hn.1
    apply Subtype.ext
    have hinj : Function.Injective (p (σ n) ⟨0, Nat.zero_le k⟩) := by
      intro x y hxy
      apply Subtype.ext
      have he := ((m (σ n)).puncturedMarking A).injective hxy
      have hv := congrArg (fun z : ↥((A : Set S)ᶜ) => (z : S)) he
      simpa only [LocalMap.regularIterateMap, Function.iterate_zero, id_eq] using hv
    exact hinj (((hp (σ n) ⟨0, Nat.zero_le k⟩).monodromy
      (placedLoopClass K ψ hb (σ n) g).toPath (x (σ n) ⟨0, Nat.zero_le k⟩)).2.trans
        (x (σ n) ⟨0, Nat.zero_le k⟩).2.symm)
  · filter_upwards [hlim j g] with n hn
    exact ⟨hp (σ n) j, x (σ n) j, rfl, hn⟩

end Thurston
