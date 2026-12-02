module

public import Thurston.Levy.StableActualCapWinding
public import Thurston.Levy.StableCapAtlasTests
public import Thurston.Levy.PlacedCapParametrization

@[expose] public section

/-! # The compact atlas tests needed for simultaneous actual cap winding -/

open Set Filter Function Metric Topology LiZhongQC TauCeti TauCeti.UniversalCover
open scoped ContDiff Manifold
noncomputable section
namespace Thurston

/-- Choose finitely many compact tests before the core embeddings
are chosen. Every compatible placement respecting these tests has
the correct winding on all the actual marked cap circles. -/
theorem StableCoverAtlas.exists_tests_for_actual_cap_winding
    {B : Type*} [TopologicalSpace B] [T2Space B] [LocallyPathConnectedSpace B]
    [SemilocallySimplyConnectedSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ω B]
    {X Y : ℕ → Type*} [∀ n, TopologicalSpace (X n)] [∀ n, T2Space (X n)]
    [∀ n, ChartedSpace ℂ (X n)] [∀ n, IsManifold 𝓘(ℂ) ω (X n)]
    [∀ n, TopologicalSpace (Y n)] [∀ n, ChartedSpace ℂ (Y n)]
    [∀ n, IsManifold 𝓘(ℂ) ω (Y n)]
    {b : B} {H : Subgroup (FundamentalGroup B b)}
    {E : StableConformalPlacements (X := X) b} {p : (n : ℕ) → Y n → X n}
    (A : StableCoverAtlas E H p) (hp : ∀ n, IsCoveringMap (p n))
    (hpd : ∀ n y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (p n) y)
    {D : PuncturedEndAtlas B} (Dends : StableComponentEnds E D)
    (y : ∀ n, Y n)
    (q : (n : ℕ) → Y n → ℂ → ℂ) (hq : ∀ n, IsHolQuadDiff (q n))
    (Q : SubgroupQuotient b H → ℂ → ℂ) (hQ : IsHolQuadDiff Q)
    (hLim : ∀ i, TendstoLocallyUniformlyOn
      (fun n z => pbQD (q n) (A.chart n i) z z) (Q (A.a i)) atTop (chartAt ℂ (A.a i) '' A.W i))
    {I : Type*} [Finite I] (K : Set (SubgroupQuotient b H))
    (f : I → ℂ → SubgroupQuotient b H) (U C : I → Set ℂ)
    (hU : ∀ i, IsOpen (U i)) (hC : ∀ i, IsCompact (C i)) (hCU : ∀ i, C i ⊆ U i)
    (hf : ∀ i z, z ∈ U i → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (f i) z)
    (hK : ∀ i, MapsTo (f i) (U i) K)
    (κ : I → D.Index) (d : I → ℕ) (L : I → Set ℂ)
    (hL : ∀ i, IsCompact (L i)) (hLS : ∀ i, L i ⊆ unitDiscPuncturedOpen)
    (hPow : ∀ i, MapsTo (fun z : ℂ => z ^ d i) (U i) (interior (L i)))
    (hP : ∀ i, EqOn (subgroupQuotientProj b H ∘ f i)
      ((puncturedEndChart D.cap D.embedding (κ i)).symm ∘ (fun z : ℂ => z ^ d i)) (U i))
    (ρ : I → ℝ) (hρ : ∀ i, 0 < ρ i)
    (hCircle : ∀ i, MapsTo (fun z : Circle => (ρ i : ℂ) * (z : ℂ)) univ (C i))
    (α : I → C(Circle, {z : ℂ // z ≠ 0}))
    (hα : ∀ i (z : Circle), (α i z : ℂ) =
      pbQD Q (f i) ((ρ i : ℂ) * (z : ℂ)) ((ρ i : ℂ) * (z : ℂ)) *
        (Complex.I * ((ρ i : ℂ) * (z : ℂ))) ^ 2) :
    ∃ s : (i : I) → Finset (C i), let J := (i : I) × ↥(s i)
      ∃ (k : J → ℕ) (P : J → Set K),
        (∀ j, IsCompact (P j) ∧ ∀ x : K, x ∈ P j → (x : SubgroupQuotient b H) ∈ A.W (k j)) ∧
        ∀ (F : ∀ n, C(K, Y n)),
          (∀ᶠ n in atTop, ∃ h : MapsTo (subgroupQuotientProj b H) K (E.core n),
            ∀ x : K, p n (F n x) = E.place n ⟨subgroupQuotientProj b H x, h x.2⟩) →
          (∀ᶠ n in atTop, ∀ j (x : K), x ∈ P j → ∃ h : subgroupQuotientProj b H x ∈ A.U (k j),
            F n x = A.placedSection n (k j) ⟨subgroupQuotientProj b H x, h⟩) →
          ∃ g : ∀ i n, ℂ → Y n,
            (∀ i n z (hz : z ∈ U i), g i n z = F n ⟨f i z, hK i hz⟩) ∧
            (∀ᶠ n in atTop, ∀ i z, z ∈ U i → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (g i n) z) ∧
            (∀ i, ∃ V : Set ℂ, IsOpen V ∧ C i ⊆ V ∧ V ⊆ U i ∧
              TendstoLocallyUniformlyOn (fun n z => pbQD (q n) (g i n) z z)
                (fun z => pbQD Q (f i) z z) atTop V) ∧
            ∀ᶠ n in atTop, ∀ i, ∃ αn : C(Circle, {z : ℂ // z ≠ 0}),
              nonzeroLoopDegree αn = nonzeroLoopDegree (α i) ∧
              ∀ z : Circle, (αn z : ℂ) = pbQD (q n) (g i n) ((ρ i : ℂ) * (z : ℂ)) ((ρ i : ℂ) * (z : ℂ)) *
                (Complex.I * ((ρ i : ℂ) * (z : ℂ))) ^ 2 := by
  have hfC (i : I) : ContinuousOn (f i) (U i) := fun z hz => (hf i z hz).continuousAt.continuousWithinAt
  obtain ⟨s, k, δ, r, R, P, hCover, hPcomp, hPatch⟩ :=
    A.exists_compact_tests_for_cap_collars K U C hU hC hCU f hfC hK
  refine ⟨s, k, P, hPcomp, fun F hProj hSec => ?_⟩
  have hG (i : I) := exists_holomorphic_placed_cap_parametrization Dends (κ i)
    (subgroupQuotientProj b H) p hp hpd y F hProj (hU i) (hL i) (hLS i)
    (f i) (hfC i) (hK i) (d i) (hPow i) (hP i)
  choose g hg hGhol using hG
  have hLocal (i : I) :
      (∃ V : Set ℂ, IsOpen V ∧ C i ⊆ V ∧ V ⊆ U i ∧
        TendstoLocallyUniformlyOn (fun n z => pbQD (q n) (g i n) z z)
          (fun z => pbQD Q (f i) z z) atTop V) ∧
      ∀ᶠ n in atTop, ∃ αn : C(Circle, {z : ℂ // z ≠ 0}),
        nonzeroLoopDegree αn = nonzeroLoopDegree (α i) ∧
        ∀ z : Circle, (αn z : ℂ) = pbQD (q n) (g i n) ((ρ i : ℂ) * (z : ℂ)) ((ρ i : ℂ) * (z : ℂ)) *
          (Complex.I * ((ρ i : ℂ) * (z : ℂ))) ^ 2 := by
    let j (x : s i) := (⟨i, x⟩ : (l : I) × ↥(s l))
    let W (x : s i) := ball (((x : C i) : ℂ)) (δ (j x))
    have hSub (x : s i) : W x ⊆ U i := (hPatch (j x)).2.2.2.1
    have hAg (x : s i) : ∀ᶠ n in atTop, ∀ z ∈ W x,
        ∃ h : subgroupQuotientProj b H (f i z) ∈ A.U (k (j x)),
          g i n z = A.placedSection n (k (j x)) ⟨subgroupQuotientProj b H (f i z), h⟩ := by
      filter_upwards [hSec] with n hn z hz
      obtain ⟨h, hPz⟩ := (hPatch (j x)).2.2.2.2.2.2 z hz
      obtain ⟨hU, hEq⟩ := hn (j x) ⟨f i z, h⟩ hPz
      exact ⟨hU, (hg i n z (hSub x hz)).trans hEq⟩
    have h := A.eventually_winding_on_placed_cap q hq Q hQ hLim (fun x => k (j x)) W (fun _ => isOpen_ball)
      (f i) (fun x z hz => hf i z (hSub x hz)) (fun x => (hPatch (j x)).2.2.2.2.1)
      (g i) (fun x => (hGhol i).mono fun n hn z hz => (hn z (hSub x hz)).1)
      (fun x => r (j x)) (fun x => R (j x)) (fun x => (hPatch (j x)).1)
      (fun x => (hPatch (j x)).2.1) (fun x => (hPatch (j x)).2.2.1)
      (fun x => (hPatch (j x)).2.2.2.2.2.1)
      (fun x => (hGhol i).mono fun n hn z hz => (hn z (hSub x hz)).2)
      hAg (hρ i) ((hCircle i).mono subset_rfl (hCover i)) (α i) (hα i)
    exact ⟨⟨⋃ x, W x, isOpen_iUnion (fun _ => isOpen_ball), hCover i, iUnion_subset hSub, h.1⟩, h.2⟩
  exact ⟨g, hg, Filter.eventually_all.2 (fun i => (hGhol i).mono fun n hn z hz => (hn z hz).1),
    fun i => (hLocal i).1, Filter.eventually_all.2 fun i => (hLocal i).2⟩
end Thurston

