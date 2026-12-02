module

public import Thurston.Levy.ActualIterateLimitCovers
public import Thurston.Levy.LimitingCoverFibre

@[expose] public section

/-! # The actual limiting pointed covering tower -/

open Set Filter Function Topology LiZhongQC SurfaceDynamics TauCeti TauCeti.UniversalCover
open scoped Manifold ContDiff
noncomputable section

namespace Thurston

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {f : LocalMap S} {A : Finset S}

/-- Closed lifts in the canonical limiting covering are precisely the
elements of the corresponding stabilized subgroup. -/
theorem limitingCover_monodromy_fixes_iff
    {B : Type*} [TopologicalSpace B] [LocallyPathConnectedSpace B]
    [SemilocallySimplyConnectedSpace B] (b : B) (H : Subgroup (FundamentalGroup B b))
    (g : FundamentalGroup B b) :
    (isCoveringMap_subgroupQuotientProj b H).monodromy g.toPath (SubgroupQuotient.basepointFiber b H) =
      SubgroupQuotient.basepointFiber b H ↔ g ∈ H := by
  have h := limitingCover_monodromy_eq_iff b H g 1
  rw [show (1 : FundamentalGroup B b).toPath = Path.Homotopic.Quotient.refl b from rfl,
    IsCoveringMap.monodromy_refl, id_eq, mul_one, Subgroup.inv_mem_iff] at h
  exact h

/-- The stabilized actual iterate coverings yield a pointed tower
of connected holomorphic covers of the same stable component.
Their closed-lift tests are exactly the eventual tests in the
corresponding actual iterates. -/
theorem exists_limiting_tower_of_actual_iterate_covers
    (hf : Continuous f.map) (hsing : f.singularValues ⊆ (A : Set S))
    (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    (m : ℕ → MarkedStructure S) (k : ℕ)
    {B : Type*} [TopologicalSpace B] [LocallyPathConnectedSpace B] [SemilocallySimplyConnectedSpace B]
    [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ω B] {b : B} [Countable (FundamentalGroup B b)]
    (K : ℕ → Set B) (hK : ∀ L : Set B, IsCompact L → ∀ᶠ n in atTop, L ⊆ K n)
    (ψ : ∀ n, C(K n, puncturedOpens ((m n).markImage A))) (hb : ∀ n, b ∈ K n)
    (e : ∀ n, (markedRegularIterateProjection (f := f) (A := A) (m n) k) ⁻¹' {ψ n ⟨b, hb n⟩}) :
    let J := Set.Iic k
    ∃ (σ : ℕ → ℕ) (H : J → Subgroup (FundamentalGroup B b))
      (F : ∀ {i j : J}, i ≤ j → C(SubgroupQuotient b (H j), SubgroupQuotient b (H i))),
      StrictMono σ ∧ Antitone H ∧ H ⟨0, Nat.zero_le k⟩ = ⊤ ∧
      (∀ {i j : J} (h : i ≤ j), IsCoveringMap (F h) ∧ ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (F h) ∧
        F h (SubgroupQuotient.basepoint b (H j)) = SubgroupQuotient.basepoint b (H i) ∧
        subgroupQuotientProj b (H i) ∘ F h = subgroupQuotientProj b (H j)) ∧
      ∀ (j : J) g, ∀ᶠ n in atTop,
        ∃ (pj : IsCoveringMap (markedRegularIterateProjection (f := f) (A := A) (m (σ n)) j))
          (ej : (markedRegularIterateProjection (f := f) (A := A) (m (σ n)) j) ⁻¹' {ψ (σ n) ⟨b, hb (σ n)⟩}),
          (ej : f.regularIterateDomain (A : Set S) j) =
            f.regularIterateBetween (A : Set S) j.2 (e (σ n)) ∧
          (pj.monodromy (placedLoopClass K ψ hb (σ n) g).toPath ej = ej ↔
            (isCoveringMap_subgroupQuotientProj b (H j)).monodromy g.toPath
              (SubgroupQuotient.basepointFiber b (H j)) = SubgroupQuotient.basepointFiber b (H j)) := by
  intro J
  obtain ⟨σ, H, hσ, hH, hH₀, hTests⟩ :=
    exists_stabilising_actual_iterate_cover_subgroups hf hsing hA m k K hK ψ hb e
  obtain ⟨F, hF⟩ := exists_holomorphic_limitingCover_maps b H hH
  refine ⟨σ, H, fun {i j} h => F h, hσ, hH, hH₀, fun {_ _} h => hF h, fun j g => ?_⟩
  filter_upwards [hTests j g] with n hn
  obtain ⟨pj, ej, heq, hg⟩ := hn
  exact ⟨pj, ej, heq, hg.trans (limitingCover_monodromy_fixes_iff b (H j) g).symm⟩

end Thurston

