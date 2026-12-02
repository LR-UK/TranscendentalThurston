module

public import Thurston.Levy.PlacedCapWindingTests
public import Thurston.Levy.CompatibleStableCoreEmbeddings

@[expose] public section

/-! # A single marked placement for the entire family of cap collars -/

open Set Filter Function Metric Topology LiZhongQC TauCeti TauCeti.UniversalCover
open scoped ContDiff Manifold
noncomputable section
namespace Thurston

universe u v w

/-- The finite collar tests can all be imposed on one system of
commuting placements of the entire closed core tower. The coefficient
limits and winding identities then refer to these same placements. -/
theorem exists_compatible_placements_with_cap_windings
    {B : Type u} [TopologicalSpace B] [T2Space B] [LocallyPathConnectedSpace B]
    [SemilocallySimplyConnectedSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ω B]
    {J : Type v} [Finite J] [Preorder J]
    {X : ℕ → Type w} [∀ n, TopologicalSpace (X n)] [∀ n, T2Space (X n)]
    [∀ n, ChartedSpace ℂ (X n)] [∀ n, IsManifold 𝓘(ℂ) ω (X n)]
    {Y : J → ℕ → Type w} [∀ j n, TopologicalSpace (Y j n)] [∀ j n, T2Space (Y j n)]
    [∀ j n, ChartedSpace ℂ (Y j n)] [∀ j n, IsManifold 𝓘(ℂ) ω (Y j n)]
    {b : B} (E : StableConformalPlacements (X := X) b)
    (H : J → Subgroup (FundamentalGroup B b)) [∀ j, T2Space (SubgroupQuotient b (H j))]
    (p : ∀ j n, Y j n → X n) (hp : ∀ j n, IsCoveringMap (p j n))
    (hpHol : ∀ j n y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (p j n) y)
    (A : (j : J) → StableCoverAtlas E (H j) (p j))
    (e : ∀ j n, p j n ⁻¹' {E.place n ⟨b, E.base_mem n⟩})
    (ha : ∀ j, (A j).a 0 = (SubgroupQuotient.basepointFiber b (H j) : SubgroupQuotient b (H j)))
    (hA : ∀ j, ∀ᶠ n in atTop, ∃ h : b ∈ (A j).U 0,
      (A j).placedSection n 0 ⟨b, h⟩ = (e j n : Y j n))
    (hFin : ∀ j x, (subgroupQuotientProj b (H j) ⁻¹' {x}).Finite)
    (L : ∀ {i j : J}, i ≤ j → C(SubgroupQuotient b (H j), SubgroupQuotient b (H i)))
    (hL : ∀ {i j : J} (h : i ≤ j), subgroupQuotientProj b (H i) ∘ L h = subgroupQuotientProj b (H j))
    (hL₀ : ∀ {i j : J} (h : i ≤ j),
      L h (SubgroupQuotient.basepointFiber b (H j) : SubgroupQuotient b (H j)) =
        (SubgroupQuotient.basepointFiber b (H i) : SubgroupQuotient b (H i)))
    (T : ∀ n {i j : J}, i ≤ j → C(Y j n, Y i n))
    (hT : ∀ n {i j : J} (h : i ≤ j), p i n ∘ T n h = p j n)
    (hT₀ : ∀ n {i j : J} (h : i ≤ j), T n h (e j n) = (e i n : Y i n))
    {K : Set B} (hK : IsCompact K) (hb : b ∈ K)
    (hConn : ∀ j, IsPreconnected (subgroupQuotientProj b (H j) ⁻¹' K))
    {D : PuncturedEndAtlas B} (Dends : StableComponentEnds E D)
    (q : ∀ j n, Y j n → ℂ → ℂ) (hq : ∀ j n, IsHolQuadDiff (q j n))
    (Q : ∀ j, SubgroupQuotient b (H j) → ℂ → ℂ) (hQ : ∀ j, IsHolQuadDiff (Q j))
    (hLim : ∀ j i, TendstoLocallyUniformlyOn
      (fun n z => pbQD (q j n) ((A j).chart n i) z z) (Q j ((A j).a i)) atTop
        (chartAt ℂ ((A j).a i) '' (A j).W i))
    {I : J → Type u} [∀ j, Finite (I j)]
    (f : ∀ j, I j → ℂ → SubgroupQuotient b (H j))
    (U C : ∀ j, I j → Set ℂ)
    (hU : ∀ j i, IsOpen (U j i)) (hC : ∀ j i, IsCompact (C j i))
    (hCU : ∀ j i, C j i ⊆ U j i)
    (hf : ∀ j i z, z ∈ U j i → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (f j i) z)
    (hFK : ∀ j i, MapsTo (f j i) (U j i) (subgroupQuotientProj b (H j) ⁻¹' K))
    (κ : ∀ j, I j → D.Index) (d : ∀ j, I j → ℕ) (N : ∀ j, I j → Set ℂ)
    (hN : ∀ j i, IsCompact (N j i)) (hNS : ∀ j i, N j i ⊆ unitDiscPuncturedOpen)
    (hPow : ∀ j i, MapsTo (fun z : ℂ => z ^ d j i) (U j i) (interior (N j i)))
    (hP : ∀ j i, EqOn (subgroupQuotientProj b (H j) ∘ f j i)
      ((puncturedEndChart D.cap D.embedding (κ j i)).symm ∘ (fun z : ℂ => z ^ d j i)) (U j i))
    (ρ : ∀ j, I j → ℝ) (hρ : ∀ j i, 0 < ρ j i)
    (hCircle : ∀ j i, MapsTo (fun z : Circle => (ρ j i : ℂ) * (z : ℂ)) univ (C j i))
    (α : ∀ j, I j → C(Circle, {z : ℂ // z ≠ 0}))
    (hα : ∀ j i (z : Circle), (α j i z : ℂ) =
      pbQD (Q j) (f j i) ((ρ j i : ℂ) * (z : ℂ)) ((ρ j i : ℂ) * (z : ℂ)) *
        (Complex.I * ((ρ j i : ℂ) * (z : ℂ))) ^ 2) :
    let G (j : J) := subgroupQuotientProj b (H j)
    let K' (j : J) := G j ⁻¹' K
    let L' {i j : J} (h : i ≤ j) (x : K' j) : K' i :=
      ⟨L h x, by
        change subgroupQuotientProj b (H i) (L h x) ∈ K
        rw [show subgroupQuotientProj b (H i) (L h x) = subgroupQuotientProj b (H j) x from
          congrFun (hL h) (x : SubgroupQuotient b (H j))]
        exact x.2⟩
    ∃ (F : ∀ j n, C(K' j, Y j n)) (g : ∀ j, I j → ∀ n, ℂ → Y j n),
      (∀ᶠ n in atTop, (∀ j, IsClosedEmbedding (F j n)) ∧
        (∃ h : K ⊆ E.core n, ∀ j (x : K' j), p j n (F j n x) = E.place n ⟨G j x, h x.2⟩) ∧
        ∀ {i j : J} (h : i ≤ j) (x : K' j), T n h (F j n x) = F i n (L' h x)) ∧
      (∀ j i n z (hz : z ∈ U j i), g j i n z = F j n ⟨f j i z, hFK j i hz⟩) ∧
      (∀ᶠ n in atTop, ∀ j i z, z ∈ U j i → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (g j i n) z) ∧
      (∀ j i, ∃ V : Set ℂ, IsOpen V ∧ C j i ⊆ V ∧ V ⊆ U j i ∧
        TendstoLocallyUniformlyOn (fun n z => pbQD (q j n) (g j i n) z z)
          (fun z => pbQD (Q j) (f j i) z z) atTop V) ∧
      ∀ᶠ n in atTop, ∀ j i, ∃ β : C(Circle, {z : ℂ // z ≠ 0}),
        nonzeroLoopDegree β = nonzeroLoopDegree (α j i) ∧
        ∀ z : Circle, (β z : ℂ) = pbQD (q j n) (g j i n) ((ρ j i : ℂ) * (z : ℂ)) ((ρ j i : ℂ) * (z : ℂ)) *
          (Complex.I * ((ρ j i : ℂ) * (z : ℂ))) ^ 2 := by
  classical
  intro G K' L'
  choose s k D' hTests hUse using fun j => (A j).exists_tests_for_actual_cap_winding (hp j) (hpHol j)
    Dends (fun n => (e j n : Y j n)) (q j) (hq j) (Q j) (hQ j) (hLim j) (K' j)
    (f j) (U j) (C j) (hU j) (hC j) (hCU j) (hf j) (hFK j)
    (κ j) (d j) (N j) (hN j) (hNS j) (hPow j) (hP j) (ρ j) (hρ j) (hCircle j) (α j) (hα j)
  have hPlaced := eventually_exists_compatible_stable_core_embeddings E H p hp A e ha hA hFin L hL hL₀
    T hT hT₀ hK hb hConn k D' (fun j i => (hTests j i).1) (fun j i => (hTests j i).2)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hPlaced
  choose hPlace F hEmb hProj hComm hSec using fun n : {n : ℕ // n₀ ≤ n} => hn₀ n n.2
  let F' (j : J) (n : ℕ) : C(K' j, Y j n) :=
    if h : n₀ ≤ n then ⟨F ⟨n, h⟩ j, (hEmb ⟨n, h⟩ j).continuous⟩ else ContinuousMap.const _ (e j n)
  have hF (n : ℕ) (hn : n₀ ≤ n) (j : J) (z : K' j) : F' j n z = F ⟨n, hn⟩ j z := by
    simp only [F', dite_eq_left hn, ContinuousMap.coe_mk]
  have hEvt : ∀ᶠ n in atTop, n₀ ≤ n := eventually_ge_atTop n₀
  have hCan (j : J) := hUse j (F' j)
    (hEvt.mono fun n hn => ⟨fun z hz => hPlace ⟨n, hn⟩ hz, fun z => (congrArg (p j n) (hF n hn j z)).trans (hProj ⟨n, hn⟩ j z)⟩)
    (hEvt.mono fun n hn i z hz => by rw [hF n hn j z]; exact hSec ⟨n, hn⟩ j i z hz)
  choose g hg hHol hCon hW using hCan
  refine ⟨F', g, hEvt.mono (fun n hn => ?_), hg, Filter.eventually_all.2 hHol, hCon,
    Filter.eventually_all.2 hW⟩
  refine ⟨fun j => ?_, ⟨hPlace ⟨n, hn⟩, fun j z => ?_⟩, ?_⟩
  · simpa only [F', dite_eq_left hn, ContinuousMap.coe_mk] using hEmb ⟨n, hn⟩ j
  · rw [hF n hn j z]
    exact hProj ⟨n, hn⟩ j z
  · intro i j h z
    rw [hF n hn j z, hF n hn i (L' h z)]
    exact hComm ⟨n, hn⟩ h z

end Thurston
