module

public import Thurston.Levy.CompatiblePlacedCapWindings
public import Thurston.Levy.BufferedCapTestsOverBase

@[expose] public section

/-! # Compatible placements and coefficients for the actual end circles -/

open Set Filter Function Metric Topology LiZhongQC TauCeti TauCeti.UniversalCover
open scoped ContDiff Manifold
noncomputable section
namespace Thurston

universe u v w

/-- Cap charts, fixed compact collar tests and all actual end circles
can be placed at the same times in the entire marked covering tower. -/
theorem exists_actual_placed_cap_families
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
    (D' : ∀ j, PuncturedEndAtlas (SubgroupQuotient b (H j)))
    (t r : ∀ j, (D' j).Index → ℝ) (ht : ∀ j i, 0 < t j i) (htr : ∀ j i, t j i < r j i)
    (hr : ∀ j i, r j i < 1)
    (κ : ∀ j, (D' j).Index → D.Index) (d : ∀ j, (D' j).Index → ℕ) (hd : ∀ j i, 0 < d j i)
    (hPow : ∀ j i z, subgroupQuotientProj b (H j) ((D' j).cap i z) =
      D.cap (κ j i) (puncturedDiscPow (hd j i).ne' z))
    (hCuts : ∀ j, subgroupQuotientProj b (H j) ⁻¹' K = (⋃ i, (D' j).cap i '' {z | ‖(z : ℂ)‖ < t j i})ᶜ)
    (α : ∀ j, (D' j).Index → C(Circle, {z : ℂ // z ≠ 0}))
    (hα : ∀ j i (z : Circle), (α j i z : ℂ) =
      pbQD (Q j) (puncturedEndChart (D' j).cap (D' j).embedding i).symm
        ((r j i : ℂ) * (z : ℂ)) ((r j i : ℂ) * (z : ℂ)) * (Complex.I * ((r j i : ℂ) * (z : ℂ))) ^ 2) :
    let G (j : J) := subgroupQuotientProj b (H j)
    let K' (j : J) := G j ⁻¹' K
    let f (j : J) (i : (D' j).Index) : ℂ → SubgroupQuotient b (H j) :=
      (puncturedEndChart (D' j).cap (D' j).embedding i).symm
    let L' {i j : J} (h : i ≤ j) (x : K' j) : K' i := ⟨L h x, by
      change G i (L h x) ∈ K
      rw [show G i (L h x) = G j x from congrFun (hL h) (x : SubgroupQuotient b (H j))]
      exact x.2⟩
    ∃ (U : ∀ j, (D' j).Index → Set ℂ)
      (hF : ∀ j i, MapsTo (f j i) (U j i) (K' j))
      (F : ∀ j n, C(K' j, Y j n)) (g : ∀ j, (D' j).Index → ∀ n, ℂ → Y j n),
      (∀ j i, IsOpen (U j i) ∧ U j i ⊆ unitDiscPuncturedOpen ∧
        sphere (0 : ℂ) (r j i) ⊆ U j i ∧
        MapsTo (f j i) (U j i) (interior (K' j))) ∧
      (∀ᶠ n in atTop, (∀ j, IsClosedEmbedding (F j n)) ∧
        (∃ h : K ⊆ E.core n, ∀ j (x : K' j), p j n (F j n x) = E.place n ⟨G j x, h x.2⟩) ∧
        ∀ {i j : J} (h : i ≤ j) (x : K' j), T n h (F j n x) = F i n (L' h x)) ∧
      (∀ j i n z (hz : z ∈ U j i), g j i n z = F j n ⟨f j i z, hF j i hz⟩) ∧
      (∀ᶠ n in atTop, ∀ j i z, z ∈ U j i → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (g j i n) z) ∧
      (∀ j i, ∃ V : Set ℂ, IsOpen V ∧ sphere (0 : ℂ) (r j i) ⊆ V ∧ V ⊆ U j i ∧
        TendstoLocallyUniformlyOn (fun n z => pbQD (q j n) (g j i n) z z)
          (fun z => pbQD (Q j) (f j i) z z) atTop V) ∧
      ∀ᶠ n in atTop, ∀ j i, ∃ β : C(Circle, {z : ℂ // z ≠ 0}),
        nonzeroLoopDegree β = nonzeroLoopDegree (α j i) ∧
        ∀ z : Circle, (β z : ℂ) = pbQD (q j n) (g j i n) ((r j i : ℂ) * (z : ℂ)) ((r j i : ℂ) * (z : ℂ)) *
          (Complex.I * ((r j i : ℂ) * (z : ℂ))) ^ 2 := by
  intro G K' f L'
  let (j : J) : Finite (D' j).Index := (D' j).index_finite
  choose U M hU hUD hM hMD hMpow hLbuf hSphere hHol hParam using fun j i =>
    exists_buffered_cap_test_over_stable_component D (D' j) (t j) (ht j)
      (fun l => (htr j l).trans (hr j l)) (G j) i (κ j i) (hd j i) (hPow j i) (htr j i) (hr j i)
  have hF' (j : J) (i : (D' j).Index) : MapsTo (f j i) (U j i) (interior (K' j)) := by
    change MapsTo (f j i) (U j i) (interior (G j ⁻¹' K))
    rw [hCuts]
    exact hLbuf j i
  let hF (j) (i) : MapsTo (f j i) (U j i) (K' j) := (hF' j i).mono subset_rfl interior_subset
  have hR (j : J) (i : (D' j).Index) : 0 < r j i := (ht j i).trans (htr j i)
  have hC (j : J) (i : (D' j).Index) :
      MapsTo (fun z : Circle => (r j i : ℂ) * (z : ℂ)) univ (sphere (0 : ℂ) (r j i)) := by
    rw [← range_complex_mul_circle (hR j i)]
    exact fun z _ => mem_range_self z
  obtain ⟨F, g, hpF, hg, hgHol, hCon, hW⟩ := exists_compatible_placements_with_cap_windings E H p hp hpHol
    A e ha hA hFin L hL hL₀ T hT hT₀ hK hb hConn Dends q hq Q hQ hLim f U
    (fun j i => sphere 0 (r j i)) hU (fun _ _ => isCompact_sphere _ _) hSphere hHol hF
    κ d M hM hMD hMpow hParam r hR hC α hα
  exact ⟨U, hF, F, g, fun j i => ⟨hU j i, hUD j i, hSphere j i, hF' j i⟩,
    hpF, hg, hgHol, hCon, hW⟩

end Thurston
