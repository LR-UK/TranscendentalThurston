module

public import Thurston.Levy.ActualLimitingCoverTower
public import Thurston.Levy.StableCoverAtlas

@[expose] public section

/-! # A common based atlas for the stabilized tower of marked coverings -/

open Set Filter Function Topology TauCeti TauCeti.UniversalCover
open scoped ContDiff Manifold
noncomputable section
namespace Thurston

/-- Stabilization in the common marking and countable atlas construction
take place on the same subsequence and at every level. The base identity
cover has the full subgroup, and the chosen inverse sheets are the
distinguished atlas points. -/
theorem exists_based_stableCoverAtlas_tower
    {B : Type*} [TopologicalSpace B] [T2Space B] [PathConnectedSpace B]
    [LocallyPathConnectedSpace B] [SemilocallySimplyConnectedSpace B]
    [SecondCountableTopology B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ω B]
    {b : B} [Countable (FundamentalGroup B b)]
    {J : Type*} [Preorder J] [Countable J] (j₀ : J)
    {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)] [∀ n, ChartedSpace ℂ (X n)]
    [∀ n, IsManifold 𝓘(ℂ) ω (X n)]
    {Y : J → ℕ → Type*} [∀ j n, TopologicalSpace (Y j n)] [∀ j n, ChartedSpace ℂ (Y j n)]
    [∀ j n, IsManifold 𝓘(ℂ) ω (Y j n)]
    (E : StableConformalPlacements (X := X) b)
    (p : (j : J) → (n : ℕ) → Y j n → X n) (hp : ∀ j n, IsCoveringMap (p j n))
    (hpd : ∀ j n y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (p j n) y)
    (hInj : ∀ n, Injective (p j₀ n))
    (e : (j : J) → (n : ℕ) → p j n ⁻¹' {E.place n ⟨b, E.base_mem n⟩})
    (Q : ∀ n {i j : J}, i ≤ j → C(Y j n, Y i n))
    (hQ : ∀ n {i j : J} (h : i ≤ j), p i n ∘ Q n h = p j n)
    (hQ₀ : ∀ n {i j : J} (h : i ≤ j), Q n h (e j n) = (e i n : Y i n)) :
    ∃ (σ : ℕ → ℕ) (hσ : StrictMono σ) (H : J → Subgroup (FundamentalGroup B b))
      (A : (j : J) → StableCoverAtlas (E.alongSubsequence σ hσ) (H j) (fun n => p j (σ n)))
      (L : ∀ {i j : J}, i ≤ j → C(SubgroupQuotient b (H j), SubgroupQuotient b (H i))),
      Antitone H ∧ H j₀ = ⊤ ∧
      (∀ {i j : J} (h : i ≤ j), IsCoveringMap (L h) ∧ ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (L h) ∧
        L h (SubgroupQuotient.basepoint b (H j)) = SubgroupQuotient.basepoint b (H i) ∧
        subgroupQuotientProj b (H i) ∘ L h = subgroupQuotientProj b (H j)) ∧
      ∀ j, (A j).a 0 = (SubgroupQuotient.basepointFiber b (H j) : SubgroupQuotient b (H j)) ∧
        ∀ᶠ n in atTop, ∃ hb : b ∈ (A j).U 0, (A j).placedSection n 0 ⟨b, hb⟩ = (e j (σ n) : Y j (σ n)) := by
  obtain ⟨σ, H, hσ, hH, hTests⟩ := exists_stabilising_subsequence_of_placed_coverings
    E.core E.exhausts E.place E.base_mem (fun n j => p j n) (fun n j => hp j n)
    (fun n j => e j n) (fun n {i j} h => Q n h)
    (fun n _ _ h => hQ n h) (fun n _ _ h => hQ₀ n h)
  have hH₀ : H j₀ = ⊤ := by
    apply top_unique
    intro g _
    obtain ⟨n, hn⟩ := (hTests j₀ g).exists
    apply hn.1
    apply Subtype.ext
    exact hInj _ (((hp j₀ (σ n)).monodromy
      (placedLoopClass E.core E.place E.base_mem (σ n) g).toPath (e j₀ (σ n))).2.trans
      (e j₀ (σ n)).2.symm)
  let P := E.alongSubsequence σ hσ
  have hTest (j : J) (g : FundamentalGroup B b) : ∀ᶠ n in atTop,
      (hp j (σ n)).monodromy (placedLoopClass P.core P.place P.base_mem n g).toPath
        (e j (σ n)) = e j (σ n) ↔
        (isCoveringMap_subgroupQuotientProj b (H j)).monodromy g.toPath
          (SubgroupQuotient.basepointFiber b (H j)) = SubgroupQuotient.basepointFiber b (H j) := by
    filter_upwards [hTests j g] with n hn
    exact hn.trans (limitingCover_monodromy_fixes_iff b (H j) g).symm
  choose A ha hA using fun j => exists_stableCoverAtlas P (H j) (fun n => p j (σ n))
    (fun n => hp j (σ n)) (fun n => hpd j (σ n)) (fun n => e j (σ n)) (hTest j)
  obtain ⟨L, hL⟩ := exists_holomorphic_limitingCover_maps b H hH
  exact ⟨σ, hσ, H, A, fun {_ _} h => L h, hH, hH₀, (fun {_ _} h => hL h), fun j => ⟨ha j, hA j⟩⟩

end Thurston

