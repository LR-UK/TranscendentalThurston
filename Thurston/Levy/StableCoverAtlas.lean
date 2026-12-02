module

public import Thurston.Levy.LimitingCoverCoordinateDiscs
public import Thurston.Levy.PlacedBasedSections
public import Thurston.Levy.StableSheetSequence
public import LiZhongQC.Lemmas.FiniteTypeCover
public import TauCeti.Topology.Covering.Countable

@[expose] public section

/-! # A countable placed atlas on the limiting cover -/

open Set Filter Function Metric Topology LiZhongQC TauCeti TauCeti.UniversalCover
open scoped Manifold ContDiff
noncomputable section
namespace Thurston

variable {B : Type*} [TopologicalSpace B] [T2Space B] [LocallyPathConnectedSpace B]
  [SemilocallySimplyConnectedSpace B] [ChartedSpace ℂ B]
  {X Y : ℕ → Type*} [∀ n, TopologicalSpace (X n)] [∀ n, ChartedSpace ℂ (X n)]
  [∀ n, TopologicalSpace (Y n)] [∀ n, ChartedSpace ℂ (Y n)]
  [∀ n, IsManifold 𝓘(ℂ) ω (Y n)]
  {b : B} {H : Subgroup (FundamentalGroup B b)}

/-- The same based sheets supply the reference chart, its moving
holomorphic image, and the stabilized tests at overlapping points. -/
structure StableCoverAtlas (E : StableConformalPlacements (X := X) b)
    (H : Subgroup (FundamentalGroup B b)) (p : (n : ℕ) → Y n → X n) where
  a : ℕ → SubgroupQuotient b H
  P : ℕ → Set (SubgroupQuotient b H)
  W : ℕ → Set (SubgroupQuotient b H)
  U : ℕ → Set B
  radius : ℕ → ℝ
  radius_pos : ∀ i, 0 < radius i
  radius_small : ∀ i, radius i < E.radius (subgroupQuotientProj b H (a i))
  openW : ∀ i, IsOpen (W i)
  chartW : ∀ i, W i ⊆ (chartAt ℂ (a i)).source
  partition : IsChartPartition (SubgroupQuotient b H) a P
  partition_sub : ∀ i, P i ⊆ W i
  round : ∀ i, chartAt ℂ (a i) '' W i =
    ball (chartAt ℂ (subgroupQuotientProj b H (a i)) (subgroupQuotientProj b H (a i))) (radius i)
  openU : ∀ i, IsOpen (U i)
  reference : (i : ℕ) → C(U i, SubgroupQuotient b H)
  reference_projection : ∀ i (z : U i), subgroupQuotientProj b H (reference i z) = z
  reference_section : ∀ i x, x ∈ W i →
    ∃ hx : subgroupQuotientProj b H x ∈ U i, reference i ⟨subgroupQuotientProj b H x, hx⟩ = x
  placedSection : (n : ℕ) → (i : ℕ) → C(U i, Y n)
  placed_projection : ∀ i, ∀ᶠ n in atTop, ∃ hu : U i ⊆ E.core n,
    ∀ z : U i, p n (placedSection n i z) = E.place n ⟨z, hu z.2⟩
  overlap : ∀ i j x (hxi : x ∈ U i) (hxj : x ∈ U j), ∀ᶠ n in atTop,
    placedSection n i ⟨x, hxi⟩ = placedSection n j ⟨x, hxj⟩ ↔
      reference i ⟨x, hxi⟩ = reference j ⟨x, hxj⟩
  chart : (n : ℕ) → ℕ → ℂ → Y n
  holomorphic : ∀ n i z, z ∈ chartAt ℂ (a i) '' W i →
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (chart n i) z
  placed_chart : ∀ i, ∀ᶠ n in atTop,
    let d := subgroupQuotientProj b H (a i)
    let D := ball (chartAt ℂ d d) (radius i)
    ∃ h : MapsTo (E.coordinate n d) D (U i),
      (∀ z (hz : z ∈ D), chart n i z = placedSection n i ⟨E.coordinate n d z, h hz⟩ ∧
        p n (chart n i z) = E.chart n d z ∧ MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (chart n i) z) ∧
      InjOn (chart n i) D

/-- Classical stable conformal placements and fixed closed-lift tests
produce the countable based atlas on a connected limiting cover. -/
theorem exists_stableCoverAtlas [SecondCountableTopology B] [PathConnectedSpace B]
    [∀ n, IsManifold 𝓘(ℂ) ω (X n)]
    (E : StableConformalPlacements (X := X) b)
    (H : Subgroup (FundamentalGroup B b)) (p : (n : ℕ) → Y n → X n)
    (hp : ∀ n, IsCoveringMap (p n))
    (hpd : ∀ n y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (p n) y)
    (e : (n : ℕ) → p n ⁻¹' {E.place n ⟨b, E.base_mem n⟩})
    (hstabilise : ∀ g : FundamentalGroup B b, ∀ᶠ n in atTop,
      (hp n).monodromy (placedLoopClass E.core E.place E.base_mem n g).toPath (e n) = e n ↔
        (isCoveringMap_subgroupQuotientProj b H).monodromy g.toPath
          (SubgroupQuotient.basepointFiber b H) = SubgroupQuotient.basepointFiber b H) :
    ∃ A : StableCoverAtlas E H p,
      A.a 0 = (SubgroupQuotient.basepointFiber b H : SubgroupQuotient b H) ∧
      ∀ᶠ n in atTop, ∃ h : b ∈ A.U 0, A.placedSection n 0 ⟨b, h⟩ = (e n : Y n) := by
  classical
  let Z := SubgroupQuotient b H
  let G := subgroupQuotientProj b H
  let hG := isCoveringMap_subgroupQuotientProj b H
  let v := SubgroupQuotient.basepointFiber b H
  letI : SecondCountableTopology Z := hG.secondCountableTopology
  have hDisc (x : Z) := exists_limitingCover_coordinate_discs x (E.radius_pos (G x))
  choose r s hr hrs hs htar hbtar hU hUc hUs hcentre hW hWcentre hWchart hround S hS hSW using hDisc
  let U (x : Z) := (chartAt ℂ (G x)).symm '' ball (chartAt ℂ (G x) (G x)) (s x)
  let W (x : Z) := (chartAt ℂ x).symm '' ball (chartAt ℂ x x) (r x)
  obtain ⟨a', P', hP', hPW'⟩ := s82cmp_exists_chartPartition W hW hWcentre hWchart
  let a : ℕ → Z := fun i => Nat.casesOn i (v : Z) a'
  let P : ℕ → Set Z := fun i => Nat.casesOn i ∅ P'
  have hP : IsChartPartition Z a P := by
    refine ⟨?_, ?_, ?_⟩
    · intro j
      cases j with
      | zero => exact ⟨empty_subset _, by simp [P]⟩
      | succ j => exact hP'.1 j
    · intro i j hij
      cases i with
      | zero => simp [P]
      | succ i =>
        cases j with
        | zero => simp [P]
        | succ j => exact hP'.2.1 (fun h => hij (congrArg Nat.succ h))
    · refine eq_univ_iff_forall.2 fun x => ?_
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hP'.2.2.symm ▸ mem_univ x)
      exact mem_iUnion.2 ⟨i + 1, hi⟩
  have hPW (j : ℕ) : P j ⊆ W (a j) := by
    cases j with
    | zero => exact empty_subset _
    | succ j => exact hPW' j
  let u (i : ℕ) : U (a i) := ⟨G (a i), hcentre (a i)⟩
  have hScentre (i : ℕ) : S (a i) (u i) = a i := by
    obtain ⟨h, he⟩ := hSW (a i) (a i) (hWcentre (a i))
    exact he
  let γ (i : ℕ) : Path (v : Z) (a i) :=
    match i with
    | 0 => Path.refl _
    | j + 1 => PathConnectedSpace.somePath _ _
  let c (i : ℕ) : Path b (u i : B) :=
    ((γ i).map hG.continuous).cast v.2.symm rfl
  have hSpath (i : ℕ) : S (a i) (u i) =
      (hG.monodromy (Path.Homotopic.Quotient.mk (c i)) v : Z) := by
    have hγ : G ∘ (γ i).toContinuousMap = c i := by
      funext t
      rfl
    rw [hScentre]
    exact ((hG.monodromy_eq_apply_one hγ (γ i).source).trans (γ i).target).symm
  have hBased (i : ℕ) := by
    letI : SimplyConnectedSpace (U (a i)) := hUs (a i)
    letI : LocallyPathConnectedSpace (U (a i)) := (hU (a i)).locallyPathConnectedSpace
    exact exists_eventually_placedBasedSection E.core E.exhausts E.place E.base_mem p hp e
      (U (a i)) (hUc (a i)) (u i) (c i)
  choose g hg using hBased
  have hgproj (i : ℕ) : ∀ᶠ n in atTop, ∃ hu : U (a i) ⊆ E.core n,
      ∀ z : U (a i), p n (g i n z) = E.place n ⟨z, hu z.2⟩ := by
    filter_upwards [hg i] with n hn
    exact ⟨hn.choose, hn.choose_spec.choose_spec.1⟩
  have hKU (i : ℕ) : (chartAt ℂ (G (a i))).symm ''
      closedBall (chartAt ℂ (G (a i)) (G (a i))) (r (a i)) ⊆ U (a i) :=
    image_mono (closedBall_subset_ball (hrs (a i)))
  have hSmall (i : ℕ) := (hrs (a i)).trans (hs (a i))
  have hMov (i : ℕ) := E.exists_holomorphic_sheet_sequence p hp hpd (G (a i))
      (hr (a i)) (hSmall i) (hU (a i)) (hKU i) (g i) (fun n => e n) (hgproj i)
  choose F hF hFm using hMov
  have hR (i : ℕ) : chartAt ℂ (a i) '' W (a i) =
      ball (chartAt ℂ (G (a i)) (G (a i))) (r (a i)) :=
    (hround (a i)).trans (congrArg (fun v => ball v (r (a i))) (chartAt_limitingCover_apply (a i) (a i)))
  refine ⟨{
    a := a, P := P, W := W ∘ a, U := U ∘ a, radius := r ∘ a
    radius_pos := fun i => hr (a i), radius_small := hSmall
    openW := fun i => hW (a i), chartW := fun i => hWchart (a i)
    partition := hP, partition_sub := hPW, round := hR
    openU := fun i => hU (a i), reference := fun i => S (a i)
    reference_projection := fun i => hS (a i), reference_section := fun i => hSW (a i)
    placedSection := fun n i => g i n, placed_projection := hgproj
    overlap := ?_, chart := fun n i => F i n, holomorphic := ?_, placed_chart := hFm }, rfl, ?_⟩
  · intro i j x hxi hxj
    letI : SimplyConnectedSpace (U (a i)) := hUs (a i)
    letI : SimplyConnectedSpace (U (a j)) := hUs (a j)
    exact eventually_placedBasedSections_overlap_iff hG v E.core E.exhausts E.place E.base_mem p hp e
      hstabilise (u i) (u j) (c i) (c j) (S (a i)) (S (a j)) (hS (a i)) (hS (a j))
      (hSpath i) (hSpath j) (g i) (g j) (hg i) (hg j) hxi hxj
  · intro n i z hz
    exact hF i n z (hR i ▸ hz)

  · have hv : G (v : Z) = b := v.2
    have hbU : b ∈ U (a 0) := hv ▸ (u 0).2
    filter_upwards [hg 0] with n hn
    obtain ⟨hU, hc, -, he⟩ := hn
    let Γ := placedPath (hx := E.base_mem n) (hy := hU (u 0).2) (E.place n) (c 0) hc
    let F : C(unitInterval, Y n) := ContinuousMap.const _ (e n)
    have hΓ : p n ∘ F = Γ := by
      funext t
      have ht : c 0 t = b := hv
      change p n (e n) = E.place n ⟨c 0 t, hc t⟩
      exact (e n).2.trans (congrArg (E.place n) (Subtype.ext ht.symm))
    have he' := (hp n).monodromy_eq_apply_one hΓ (rfl : F 0 = (e n : Y n))
    have hu : (⟨b, hbU⟩ : U (a 0)) = u 0 := Subtype.ext hv.symm
    exact ⟨hbU, (congrArg (g 0 n) hu).trans (he.trans he')⟩

end Thurston
