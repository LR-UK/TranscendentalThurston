module

public import Thurston.Levy.StableCoverAtlasCompactEmbedding
public import TauCeti.Topology.Covering.Proper

@[expose] public section

/-! # Compatible compact embeddings at all levels of the stable covering tower -/

open Set Filter Function Metric Topology TauCeti TauCeti.UniversalCover
open scoped ContDiff Manifold
noncomputable section
namespace Thurston

/-- The selected preferred centre lies in the corresponding chart
of the stable cover atlas. -/
theorem StableCoverAtlas.centre_mem
    {B : Type*} [TopologicalSpace B] [T2Space B] [LocallyPathConnectedSpace B]
    [SemilocallySimplyConnectedSpace B] [ChartedSpace ℂ B]
    {X Y : ℕ → Type*} [∀ n, TopologicalSpace (X n)] [∀ n, ChartedSpace ℂ (X n)]
    [∀ n, TopologicalSpace (Y n)] [∀ n, ChartedSpace ℂ (Y n)]
    [∀ n, IsManifold 𝓘(ℂ) ω (Y n)]
    {b : B} {H : Subgroup (FundamentalGroup B b)}
    {E : StableConformalPlacements (X := X) b} {p : (n : ℕ) → Y n → X n}
    (A : StableCoverAtlas E H p) (i : ℕ) : A.a i ∈ A.W i := by
  let a := A.a i
  let d := subgroupQuotientProj b H a
  have hz : chartAt ℂ a a ∈ chartAt ℂ a '' A.W i := by
    rw [A.round i, chartAt_limitingCover_apply]
    exact mem_ball_self (A.radius_pos i)
  obtain ⟨x, hx, he⟩ := hz
  have hxa : x = a := (chartAt ℂ a).injOn (A.chartW i hx) (mem_chart_source ℂ a) he
  change a ∈ A.W i
  rwa [← hxa]

/-- On a finite tower, the compact core embeddings at every level
can be chosen simultaneously and commute with the actual covering
maps. Their anchor points are the selected inverse sheets. -/
theorem eventually_exists_compatible_stable_core_embeddings
    {B : Type*} [TopologicalSpace B] [T2Space B] [LocallyPathConnectedSpace B]
    [SemilocallySimplyConnectedSpace B] [ChartedSpace ℂ B]
    {J : Type*} [Finite J] [Preorder J]
    {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)] [∀ n, ChartedSpace ℂ (X n)]
    {Y : J → ℕ → Type*} [∀ j n, TopologicalSpace (Y j n)] [∀ j n, T2Space (Y j n)]
    [∀ j n, ChartedSpace ℂ (Y j n)] [∀ j n, IsManifold 𝓘(ℂ) ω (Y j n)]
    {b : B} (E : StableConformalPlacements (X := X) b)
    (H : J → Subgroup (FundamentalGroup B b)) [∀ j, T2Space (SubgroupQuotient b (H j))]
    (p : (j : J) → (n : ℕ) → Y j n → X n) (hp : ∀ j n, IsCoveringMap (p j n))
    (A : (j : J) → StableCoverAtlas E (H j) (p j))
    (e : (j : J) → (n : ℕ) → p j n ⁻¹' {E.place n ⟨b, E.base_mem n⟩})
    (ha : ∀ j, (A j).a 0 = (SubgroupQuotient.basepointFiber b (H j) : SubgroupQuotient b (H j)))
    (hA : ∀ j, ∀ᶠ n in atTop, ∃ h : b ∈ (A j).U 0,
      (A j).placedSection n 0 ⟨b, h⟩ = (e j n : Y j n))
    (hFin : ∀ j x, (subgroupQuotientProj b (H j) ⁻¹' {x}).Finite)
    (L : ∀ {i j : J}, i ≤ j → C(SubgroupQuotient b (H j), SubgroupQuotient b (H i)))
    (hL : ∀ {i j : J} (h : i ≤ j), subgroupQuotientProj b (H i) ∘ L h = subgroupQuotientProj b (H j))
    (hL₀ : ∀ {i j : J} (h : i ≤ j),
      L h (SubgroupQuotient.basepointFiber b (H j) : SubgroupQuotient b (H j)) =
        (SubgroupQuotient.basepointFiber b (H i) : SubgroupQuotient b (H i)))
    (Q : ∀ n {i j : J}, i ≤ j → C(Y j n, Y i n))
    (hQ : ∀ n {i j : J} (h : i ≤ j), p i n ∘ Q n h = p j n)
    (hQ₀ : ∀ n {i j : J} (h : i ≤ j), Q n h (e j n) = (e i n : Y i n))
    {K : Set B} (hK : IsCompact K) (hb : b ∈ K)
    (hConn : ∀ j, IsPreconnected (subgroupQuotientProj b (H j) ⁻¹' K))
    {M : J → Type*} [∀ j, Finite (M j)] (k : (j : J) → M j → ℕ)
    (D : (j : J) → M j → Set ↥(subgroupQuotientProj b (H j) ⁻¹' K))
    (hD : ∀ j m, IsCompact (D j m))
    (hDW : ∀ j m (x : ↥(subgroupQuotientProj b (H j) ⁻¹' K)),
      x ∈ D j m → (x : SubgroupQuotient b (H j)) ∈ (A j).W (k j m)) :
    let C (j : J) := subgroupQuotientProj b (H j) ⁻¹' K
    let L' {i j : J} (h : i ≤ j) (x : C j) : C i :=
      ⟨L h x, by
        change subgroupQuotientProj b (H i) (L h x) ∈ K
        have he : subgroupQuotientProj b (H i) (L h x) = subgroupQuotientProj b (H j) x :=
          congrFun (hL h) (x : SubgroupQuotient b (H j))
        rw [he]
        exact x.2⟩
    ∀ᶠ n in atTop, ∃ (h : K ⊆ E.core n) (F : (j : J) → C j ↪ Y j n),
      (∀ j, IsClosedEmbedding (F j)) ∧
      (∀ j (x : C j), p j n (F j x) = E.place n ⟨subgroupQuotientProj b (H j) x, h x.2⟩) ∧
      (∀ {i j : J} (h : i ≤ j) (x : C j), Q n h (F j x) = F i (L' h x)) ∧
      (∀ j m (x : C j), x ∈ D j m → ∃ hx : subgroupQuotientProj b (H j) x ∈ (A j).U (k j m),
        F j x = (A j).placedSection n (k j m) ⟨subgroupQuotientProj b (H j) x, hx⟩) := by
  intro C L'
  let G (j : J) := subgroupQuotientProj b (H j)
  let v (j : J) := SubgroupQuotient.basepointFiber b (H j)
  let w (j : J) : C j := ⟨v j, by
    change G j (v j) ∈ K
    rw [show G j (v j) = b from (v j).2]
    exact hb⟩
  have hComp (j : J) : IsCompact (C j) := by
    have h := (isCoveringMap_subgroupQuotientProj b (H j)).isProperMap (hFin j)
    exact h.isCompact_preimage hK
  have hW (j : J) : (w j : SubgroupQuotient b (H j)) ∈ (A j).W 0 :=
    ha j ▸ (A j).centre_mem 0
  have hExist (j : J) := (A j).eventually_exists_compact_embedding (hp j)
    (C j) (hComp j) (w j) 0 (hW j) (k j) (D j) (hD j) (hDW j)
  filter_upwards [Filter.eventually_all.2 hExist, Filter.eventually_all.2 hA, E.exhausts K hK]
    with n hE hBase hCore
  choose hDom F hFb hProj hAnchor hLocal using hE
  have hP (j : J) (x : C j) : p j n (F j x) = E.place n ⟨G j x, hCore x.2⟩ := hProj j x
  have hPt (j : J) : F j (w j) = (e j n : Y j n) := by
    obtain ⟨h1, he1⟩ := hAnchor j
    obtain ⟨h2, he2⟩ := hBase j
    have heq : (⟨G j (w j), h1⟩ : (A j).U 0) = ⟨b, h2⟩ := Subtype.ext
      (show G j (v j) = b from (v j).2)
    exact he1.trans ((congrArg ((A j).placedSection n 0) heq).trans he2)
  refine ⟨hCore, F, hFb, hP, ?_, hLocal⟩
  intro i j hj x
  let : PreconnectedSpace (C j) := isPreconnected_iff_preconnectedSpace.mp (hConn j)
  have hC : Continuous (L' hj) := ((L hj).continuous.comp continuous_subtype_val).subtype_mk _
  have hc₁ : Continuous (Q n hj ∘ F j) := (Q n hj).continuous.comp (hFb j).continuous
  have hc₂ : Continuous (F i ∘ L' hj) := (hFb i).continuous.comp hC
  have he : p i n ∘ (Q n hj ∘ F j) = p i n ∘ (F i ∘ L' hj) := by
    funext y
    change p i n (Q n hj (F j y)) = p i n (F i (L' hj y))
    have hq : p i n (Q n hj (F j y)) = p j n (F j y) := congrFun (hQ n hj) (F j y)
    rw [hq, hP j, hP i]
    exact congrArg (E.place n) (Subtype.ext (congrFun (hL hj) (y : SubgroupQuotient b (H j))).symm)
  have hw : L' hj (w j) = w i := Subtype.ext (hL₀ hj)
  have hw' : (Q n hj ∘ F j) (w j) = (F i ∘ L' hj) (w j) := by
    simp only [Function.comp_apply, hPt j, hw, hPt i]
    exact hQ₀ n hj
  exact congrFun ((hp i n).eq_of_comp_eq hc₁ hc₂ he (w j) hw') x

end Thurston
