module

public import Thurston.Levy.StableCoverAtlas
public import Thurston.Levy.CompactOverlapTests
public import Thurston.Levy.CompactSheetPlacements

@[expose] public section

/-! # Embedding a compact piece of a stable limiting cover -/

open Set Filter Function Topology LiZhongQC TauCeti TauCeti.UniversalCover
open scoped ContDiff Manifold
noncomputable section
namespace Thurston

/-- Every compact piece of a limiting cover embeds into the actual
cover over its common base placement. The sections on finitely many
local charts give this embedding. -/
theorem StableCoverAtlas.eventually_exists_compact_embedding
    {B : Type*} [TopologicalSpace B] [T2Space B] [LocallyPathConnectedSpace B]
    [SemilocallySimplyConnectedSpace B] [ChartedSpace ℂ B]
    {X Y : ℕ → Type*} [∀ n, TopologicalSpace (X n)] [∀ n, ChartedSpace ℂ (X n)]
    [∀ n, TopologicalSpace (Y n)] [∀ n, T2Space (Y n)] [∀ n, ChartedSpace ℂ (Y n)]
    [∀ n, IsManifold 𝓘(ℂ) ω (Y n)]
    {b : B} {H : Subgroup (FundamentalGroup B b)} [T2Space (SubgroupQuotient b H)]
    {E : StableConformalPlacements (X := X) b} {p : (n : ℕ) → Y n → X n}
    (A : StableCoverAtlas E H p) (hp : ∀ n, IsCoveringMap (p n))
    (K : Set (SubgroupQuotient b H)) (hK : IsCompact K)
    (x₀ : K) (i₀ : ℕ) (hx₀ : (x₀ : SubgroupQuotient b H) ∈ A.W i₀)
    {M : Type*} [Finite M] (k : M → ℕ) (D : M → Set K)
    (hD : ∀ m, IsCompact (D m))
    (hDW : ∀ m (x : K), x ∈ D m → (x : SubgroupQuotient b H) ∈ A.W (k m)) :
    ∀ᶠ n in atTop, ∃ (h : MapsTo (subgroupQuotientProj b H) K (E.core n)) (J : K ↪ Y n),
      IsClosedEmbedding J ∧ (∀ x : K, p n (J x) = E.place n ⟨subgroupQuotientProj b H x, h x.2⟩) ∧
      (∃ h₀ : subgroupQuotientProj b H x₀ ∈ A.U i₀,
        J x₀ = A.placedSection n i₀ ⟨subgroupQuotientProj b H x₀, h₀⟩) ∧
      ∀ m (x : K), x ∈ D m → ∃ hx : subgroupQuotientProj b H x ∈ A.U (k m),
        J x = A.placedSection n (k m) ⟨subgroupQuotientProj b H x, hx⟩ := by
  classical
  let G := subgroupQuotientProj b H
  let hG := isCoveringMap_subgroupQuotientProj b H
  let v : K → B := G ∘ Subtype.val
  have hv : Continuous v := hG.continuous.comp continuous_subtype_val
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hW (x : K) : ∃ i, (x : SubgroupQuotient b H) ∈ A.W i := by
    have h : (x : SubgroupQuotient b H) ∈ ⋃ i, A.P i := A.partition.2.2.symm ▸ mem_univ _
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact ⟨i, A.partition_sub i hi⟩
  choose i hi using hW
  have hSmall (x : K) : ∃ O : Set K, IsOpen O ∧ x ∈ O ∧
      closure O ⊆ (Subtype.val : K → SubgroupQuotient b H) ⁻¹' A.W (i x) := by
    have hO : IsOpen ((Subtype.val : K → SubgroupQuotient b H) ⁻¹' A.W (i x)) :=
      (A.openW (i x)).preimage continuous_subtype_val
    obtain ⟨O, hOo, hx, hSub⟩ := normal_exists_closure_subset (s := {x}) isClosed_singleton hO
      (singleton_subset_iff.2 (hi x))
    exact ⟨O, hOo, hx (mem_singleton x), hSub⟩
  choose O hOo hxO hOs using hSmall
  have hCover : (univ : Set K) ⊆ ⋃ x, O x := fun x _ => mem_iUnion.2 ⟨x, hxO x⟩
  obtain ⟨l, hl⟩ := isCompact_univ.elim_finite_subcover O hOo hCover
  let L (k : l) := v '' closure (O k)
  have hL (k : l) : IsCompact (L k) := (isClosed_closure.isCompact).image hv
  have hLU (k : l) : L k ⊆ A.U (i k) := by
    rintro _ ⟨x, hx, rfl⟩
    exact (A.reference_section (i k) x (hOs k hx)).choose
  have hTest (j k : l) : ∀ᶠ n in atTop, ∀ z (hz : z ∈ L j ∩ L k),
      A.placedSection n (i j) ⟨z, hLU j hz.1⟩ = A.placedSection n (i k) ⟨z, hLU k hz.2⟩ ↔
        A.reference (i j) ⟨z, hLU j hz.1⟩ = A.reference (i k) ⟨z, hLU k hz.2⟩ :=
    eventually_all_compact_placed_overlap_tests hG hp E.core E.place (A.openU (i j)) (A.openU (i k))
      ((hL j).inter_right (hL k).isClosed) (inter_subset_left.trans (hLU j))
      (inter_subset_right.trans (hLU k))
      (A.reference (i j)) (A.reference (i k)) (A.reference_projection (i j)) (A.reference_projection (i k))
      (fun n => A.placedSection n (i j)) (fun n => A.placedSection n (i k))
      (A.placed_projection (i j)) (A.placed_projection (i k)) (A.overlap (i j) (i k))
  have hAll : ∀ᶠ n in atTop, ∀ j k : l, ∀ z (hz : z ∈ L j ∩ L k),
      A.placedSection n (i j) ⟨z, hLU j hz.1⟩ = A.placedSection n (i k) ⟨z, hLU k hz.2⟩ ↔
        A.reference (i j) ⟨z, hLU j hz.1⟩ = A.reference (i k) ⟨z, hLU k hz.2⟩ :=
    Filter.eventually_all.2 (fun j => Filter.eventually_all.2 (hTest j))
  let S (m : M) := v '' D m
  have hSU (m : M) : S m ⊆ A.U (k m) := by
    rintro _ ⟨x, hx, rfl⟩
    exact (A.reference_section (k m) x (hDW m x hx)).choose
  have hTestD (j : l) (m : M) : ∀ᶠ n in atTop, ∀ z (hz : z ∈ L j ∩ S m),
      A.placedSection n (i j) ⟨z, hLU j hz.1⟩ = A.placedSection n (k m) ⟨z, hSU m hz.2⟩ ↔
        A.reference (i j) ⟨z, hLU j hz.1⟩ = A.reference (k m) ⟨z, hSU m hz.2⟩ :=
    eventually_all_compact_placed_overlap_tests hG hp E.core E.place (A.openU (i j)) (A.openU (k m))
      ((hL j).inter_right ((hD m).image hv).isClosed) (inter_subset_left.trans (hLU j))
      (inter_subset_right.trans (hSU m))
      (A.reference (i j)) (A.reference (k m)) (A.reference_projection (i j)) (A.reference_projection (k m))
      (fun n => A.placedSection n (i j)) (fun n => A.placedSection n (k m))
      (A.placed_projection (i j)) (A.placed_projection (k m)) (A.overlap (i j) (k m))
  have hAgree := Filter.eventually_all.2 (fun j : l => Filter.eventually_all.2 (hTestD j))
  obtain ⟨j₀, hj₀, hx₀O⟩ := mem_iUnion₂.1 (hl (mem_univ x₀))
  let j : l := ⟨j₀, hj₀⟩
  have hxj : v x₀ ∈ A.U (i j) := hLU j (mem_image_of_mem v (subset_closure hx₀O))
  obtain ⟨hxi, hRe⟩ := A.reference_section i₀ x₀ hx₀
  have hRe' : A.reference (i j) ⟨v x₀, hxj⟩ = x₀ := by
    obtain ⟨h, he⟩ := A.reference_section (i j) x₀ (hOs j (subset_closure hx₀O))
    exact he
  filter_upwards [E.exhausts (G '' K) (hK.image hG.continuous), E.injective, hAll,
    Filter.eventually_all.2 (fun j : l => A.placed_projection (i j)),
    A.overlap (i j) i₀ (v x₀) hxj hxi, hAgree] with n hcore hinj ht hproj hAnchor hTests
  let h : MapsTo G K (E.core n) := fun x hx => hcore (mem_image_of_mem G hx)
  let f (j : l) (x : K) : Y n :=
    if hx : x ∈ O j then A.placedSection n (i j) ⟨v x, hLU j (mem_image_of_mem v (subset_closure hx))⟩
    else (A.placedSection n (i j)) ⟨v j, hLU j (mem_image_of_mem v (subset_closure (hxO j)))⟩
  have hF (j : l) (x : K) (hx : x ∈ O j) :
      f j x = A.placedSection n (i j) ⟨v x, hLU j (mem_image_of_mem v (subset_closure hx))⟩ := by
    simp [f, hx]
  have hCon (j : l) : ContinuousOn (f j) (O j) := by
    apply continuousOn_iff_continuous_domRestrict.2
    have h := (A.placedSection n (i j)).continuous.comp
      ((hv.comp continuous_subtype_val).subtype_mk
        (fun x : O j => hLU j (mem_image_of_mem v (subset_closure x.2))))
    exact h.congr fun x => (hF j x x.2).symm
  have hpF (j : l) (x : K) (hx : x ∈ O j) : p n (f j x) = E.place n ⟨v x, h x.2⟩ := by
    rw [hF j x hx]
    exact (hproj j).choose_spec _
  have hrF (j : l) (x : K) (hx : x ∈ O j) :
      A.reference (i j) ⟨v x, hLU j (mem_image_of_mem v (subset_closure hx))⟩ = x := by
    obtain ⟨_, he⟩ := A.reference_section (i j) x (hOs j (subset_closure hx))
    exact he
  have hComp (j k : l) (x y : K) (hx : x ∈ O j) (hy : y ∈ O k) :
      f j x = f k y ↔ x = y := by
    have hj : v x ∈ L j := mem_image_of_mem v (subset_closure hx)
    have hk : v y ∈ L k := mem_image_of_mem v (subset_closure hy)
    constructor
    · intro he
      have hxy : v x = v y := congrArg Subtype.val (hinj ((hpF j x hx).symm.trans
        ((congrArg (p n) he).trans (hpF k y hy))))
      have hk' : v x ∈ L k := hxy.symm ▸ hk
      have hh := (hF j x hx).symm.trans (he.trans (hF k y hy))
      have ht' : A.placedSection n (i j) ⟨v x, hLU j hj⟩ =
          A.placedSection n (i k) ⟨v x, hLU k hk'⟩ :=
        hh.trans (congrArg (A.placedSection n (i k)) (Subtype.ext hxy.symm))
      have hr := (ht j k (v x) ⟨hj, hk'⟩).1 ht'
      apply Subtype.ext
      exact (hrF j x hx).symm.trans (hr.trans ((congrArg (A.reference (i k)) (Subtype.ext hxy)).trans
        (hrF k y hy)))
    · rintro rfl
      rw [hF j x hx, hF k x hy]
      exact (ht j k (v x) ⟨hj, hk⟩).2 ((hrF j x hx).trans (hrF k x hy).symm)
  have hl' : (⋃ j : l, O j) = univ := by
    refine eq_univ_iff_forall.2 fun x => ?_
    obtain ⟨j, hj, hx⟩ := mem_iUnion₂.1 (hl (mem_univ x))
    exact mem_iUnion.2 ⟨⟨j, hj⟩, hx⟩
  obtain ⟨J, hJ, hEq⟩ := exists_compact_embedding_of_chart_placements
    (fun j : l => O j) (fun j => hOo j) hl' f hCon hComp
  refine ⟨h, J, hJ, ?_, ⟨hxi, ?_⟩, ?_⟩
  · intro x
    obtain ⟨j, hx⟩ := mem_iUnion.1 (hl'.symm ▸ mem_univ x)
    rw [hEq j x hx]
    exact hpF j x hx
  · rw [hEq j x₀ hx₀O, hF j x₀ hx₀O]
    exact hAnchor.2 (hRe'.trans hRe.symm)
  · intro m x hx
    obtain ⟨q, hq⟩ := mem_iUnion.1 (hl'.symm ▸ mem_univ x)
    have hLx : v x ∈ L q := mem_image_of_mem v (subset_closure hq)
    have hSx : v x ∈ S m := mem_image_of_mem v hx
    obtain ⟨hU, hRef⟩ := A.reference_section (k m) x (hDW m x hx)
    refine ⟨hU, ?_⟩
    rw [hEq q x hq, hF q x hq]
    exact (hTests q m _ ⟨hLx, hSx⟩).2 ((hrF q x hq).trans hRef.symm)

end Thurston
