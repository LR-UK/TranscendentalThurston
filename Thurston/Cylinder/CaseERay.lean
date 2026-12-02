module

public import Thurston.Cylinder.CaseECost
public import Thurston.Cylinder.CompMapU
public import Thurston.Cylinder.AreaNull

@[expose] public section

/-! # The covering data of case (e) for the ray family

For `wLength_eq_top_case_e_flow` with `Y = (M k).carrier`, `X = U₀` and `G = compMapU`: the regular
domain `compDomain` is open, the composite restricted to it is a covering of `U₀` (when `U₀` lies in
the complement of the marks), agreeing with `compMapU`, and `compMapU` is locally injective there.

* `IsCoveringMap.codRestrict_set`, `injOn_nhds_of_isCoveringMap'` (covering given on a subtype).
* `isCoveringMap_inter_preimage` (restriction over the nonzero locus), `traj_ne_zero`.
* `isOpen_compDomain`, `exists_isCoveringMap_compMapU`, and its restriction over the regular points.
-/

open Set Filter Topology LiZhongQC
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

/-- A covering whose values lie in `W` is a covering onto `W`. -/
theorem IsCoveringMap.codRestrict_set {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]
    {p : E → B} (cov : IsCoveringMap p) {W : Set B} (hW : ∀ e, p e ∈ W) :
    IsCoveringMap (fun e => (⟨p e, hW e⟩ : W)) := by
  let h : E ≃ₜ (p ⁻¹' W) :=
    { toFun := fun e => ⟨e, hW e⟩
      invFun := fun v => v.1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_id.subtype_mk _
      continuous_invFun := continuous_subtype_val }
  exact (cov.restrictPreimage W).comp_homeomorph h

/-- **Local injectivity from a covering on an open set**: if `pr : Vc → X` is a covering agreeing
with `G` on the open set `Vc`, then `G` is injective near every point of `Vc`. -/
theorem injOn_nhds_of_isCoveringMap' {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    {Vc : Set Y} (hVco : IsOpen Vc) {pr : Vc → X} (cov : IsCoveringMap pr) {G : Y → X}
    (hπ : ∀ y (h : y ∈ Vc), pr ⟨y, h⟩ = G y) : ∀ y ∈ Vc, ∃ U ∈ 𝓝 y, InjOn G U := by
  intro y hy
  obtain ⟨e, hye, hpr⟩ := cov.isLocalHomeomorph ⟨y, hy⟩
  refine ⟨Subtype.val '' e.source,
    ((IsOpen.isOpenEmbedding_subtypeVal hVco).isOpenMap _ e.open_source).mem_nhds ⟨_, hye, rfl⟩, ?_⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
  have h1 : pr a = pr b := by rw [hπ a a.2, hπ b b.2]; exact hab
  rw [hpr] at h1
  exact congrArg Subtype.val (e.injOn ha hb h1)


/-- **A covering restricted over a subset of the base**, as a map from the corresponding subset of
the ambient space: if `pr : D → X` is a covering agreeing with `G`, then `G` restricted to
`D ∩ G⁻¹ R` is a covering onto `R` (e.g. `R` = the nonzero locus of `q`). -/
theorem isCoveringMap_inter_preimage {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    {D : Set Y} {pr : D → X} (cov : IsCoveringMap pr) {G : Y → X}
    (hπ : ∀ y (h : y ∈ D), pr ⟨y, h⟩ = G y) (R : Set X) :
    IsCoveringMap fun v : (D ∩ G ⁻¹' R : Set Y) => (⟨G v, v.2.2⟩ : R) := by
  have hmem : ∀ v : (D ∩ G ⁻¹' R : Set Y), pr ⟨v.1, v.2.1⟩ ∈ R := fun v => by
    rw [hπ]; exact v.2.2
  have hmem' : ∀ w : (pr ⁻¹' R), G w.1.1 ∈ R := fun w => by
    rw [← hπ _ w.1.2]; exact w.2
  let e : (D ∩ G ⁻¹' R : Set Y) ≃ₜ (pr ⁻¹' R) :=
    { toFun := fun v => ⟨⟨v.1, v.2.1⟩, hmem v⟩
      invFun := fun w => ⟨w.1.1, w.1.2, hmem' w⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun :=
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _) }
  have heq : (fun v : (D ∩ G ⁻¹' R : Set Y) => (⟨G v, v.2.2⟩ : R)) =
      R.restrictPreimage pr ∘ e := by
    funext v
    exact Subtype.ext (hπ v.1 v.2.1).symm
  rw [heq]
  exact (cov.restrictPreimage R).comp_homeomorph e

/-- Bi-infinite (unit-speed) trajectories avoid the zeros of `q`. -/
theorem traj_ne_zero {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {q : X → ℂ → ℂ}
    {c : ℝ → X} {t : ℝ} (h : LiZhongQC.s26v_IsTrajAt q c t) :
    q (c t) (chartAt ℂ (c t) (c t)) ≠ 0 := by
  obtain ⟨-, v, -, hqv⟩ := h
  intro h0
  rw [h0, zero_mul] at hqv
  exact zero_ne_one hqv
universe u

variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S]
  {f : SurfaceDynamics.LocalMap S}

omit [IsManifold 𝓘(ℂ) 1 S] in
/-- The regular domain of the composite is open. -/
theorem isOpen_compDomain (hf : Continuous f.map) {A : Set S} (hAc : IsClosed A)
    (M : ℕ → MarkedStructure S) (k : ℕ) : IsOpen (compDomain f A M k) :=
  ((f.continuousOn_totalize_iterate hf k).isOpen_inter_preimage (f.isOpen_iterateDomain hf k)
    hAc.isOpen_compl).preimage (M k).marking.symm.continuous

/-- **The composite as a covering of `U₀`**: if `U₀` lies in the complement of the marks and the
regular domain maps into `U₀`, the composite is a covering `compDomain → U₀` agreeing with
`compMapU`. -/
theorem exists_isCoveringMap_compMapU [T2Space S] {A : Set S} (hAfin : A.Finite)
    (hf : Continuous f.map) (hsing : f.singularValues ⊆ A)
    (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A) (M : ℕ → MarkedStructure S) (k : ℕ)
    {U₀ : TopologicalSpace.Opens (M 0).carrier}
    (hU₀C : (U₀ : Set (M 0).carrier) ⊆ ((M 0).marking '' A)ᶜ)
    (hU₀ : ∀ y ∈ compDomain f A M k, compMap f M k y ∈ U₀) (p₀ : U₀) :
    ∃ pr : compDomain f A M k → U₀, IsCoveringMap pr ∧
      ∀ y (h : y ∈ compDomain f A M k), pr ⟨y, h⟩ = compMapU f M k U₀ p₀ y := by
  have cov0 := isCoveringMap_compMap hAfin hf hsing hA M k
  set W : Set ↥(((M 0).marking '' A)ᶜ) := {x | (x : (M 0).carrier) ∈ U₀}
  have hW : ∀ v : compDomain f A M k,
      MapsTo.restrict (compMap f M k) (compDomain f A M k) _ (mapsTo_compMap M k) v ∈ W :=
    fun v => hU₀ v v.2
  have cov1 := Thurston.IsCoveringMap.codRestrict_set cov0 hW
  let e : W ≃ₜ U₀ :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun u => ⟨⟨u.1, hU₀C u.2⟩, u.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  refine ⟨fun v => ⟨compMap f M k v, hU₀ v v.2⟩, cov1.homeomorph_comp e, fun y h => ?_⟩
  apply Subtype.ext
  exact (compMapU_val (hU₀ y h)).symm

/-- The regular points of a holomorphic quadratic differential form an open set. -/
theorem isOpen_regularPoint {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q) : IsOpen {x | IsRegularPoint q x} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hqc : IsDiffFamily 2 0 q ∧
      ∀ y : X, DifferentiableOn ℂ (q y) (chartAt ℂ y).target := hq
  have hxsrc := mem_chart_source ℂ x
  have hqcont : ContinuousOn (q x ∘ chartAt ℂ x) (chartAt ℂ x).source :=
    (hqc.2 x).continuousOn.comp (chartAt ℂ x).continuousOn
      (fun _ hy => (chartAt ℂ x).map_source hy)
  have hn : IsOpen ((chartAt ℂ x).source ∩ (q x ∘ chartAt ℂ x) ⁻¹' {0}ᶜ) :=
    hqcont.isOpen_inter_preimage (chartAt ℂ x).open_source isClosed_singleton.isOpen_compl
  refine Filter.mem_of_superset (hn.mem_nhds ⟨hxsrc, hx⟩) ?_
  rintro y ⟨hy, hne⟩
  have hr := (s26u_isRegularPoint_iff hq x ((chartAt ℂ x).map_source hy)).2 hne
  rwa [(chartAt ℂ x).left_inv hy] at hr

/-- Over the regular points of `q`, the composite is a covering with an open source in the
depth-`k` surface. This is the covering locus used in the short-loop argument. -/
theorem isOpen_and_isCoveringMap_compMapU_regular {S : Type*}
    [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S]
    {f : SurfaceDynamics.LocalMap S} {A : Set S} (hAfin : A.Finite)
    (hf : Continuous f.map) (hsing : f.singularValues ⊆ A)
    (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    {M : ℕ → MarkedStructure S} {k : ℕ} (hc : IsPullbackChain f M k)
    {U₀ : TopologicalSpace.Opens (M 0).carrier}
    (hU₀C : (U₀ : Set (M 0).carrier) ⊆ ((M 0).marking '' A)ᶜ)
    (hU₀ : ∀ y ∈ compDomain f A M k, compMap f M k y ∈ U₀)
    (p₀ : U₀) {q : U₀ → ℂ → ℂ} (hq : IsHolQuadDiff q) :
    let V := compDomain f A M k ∩ compMapU f M k U₀ p₀ ⁻¹' {x | IsRegularPoint q x}
    IsOpen V ∧
      IsCoveringMap (fun v : V => (⟨compMapU f M k U₀ p₀ v, v.2.2⟩ :
        {x | IsRegularPoint q x})) := by
  have hcont : ContinuousOn (compMapU f M k U₀ p₀) (compDomain f A M k) := by
    intro y hy
    exact (mdifferentiableAt_compMapU hc p₀ hy.1 (hU₀ y hy)).continuousAt.continuousWithinAt
  obtain ⟨pr, hpr, heq⟩ := exists_isCoveringMap_compMapU hAfin hf hsing hA M k hU₀C hU₀ p₀
  exact ⟨hcont.isOpen_inter_preimage (isOpen_compDomain hf hAfin.isClosed M k)
      (isOpen_regularPoint hq), isCoveringMap_inter_preimage hpr heq _⟩

/-- The composite domain consists of unmarked points when the marks are forward invariant. -/
theorem compDomain_subset_punctured {A : Set S}
    (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    (M : ℕ → MarkedStructure S) (k : ℕ) :
    compDomain f A M k ⊆ ((M k).marking '' A)ᶜ := by
  rintro y hy ⟨x, hx, rfl⟩
  exact (f.not_mem_of_totalize_iterate_not_mem hA hy.1 hy.2)
    (by simpa only [Homeomorph.symm_apply_apply] using hx)

/-- Lift an area-null set from the downstairs open surface to the composite domain. -/
theorem IsAreaNull.preimage_compMapU {A : Set S} (hf : Continuous f.map) (hAc : IsClosed A)
    (hsing : f.singularValues ⊆ A) (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    {M : ℕ → MarkedStructure S} {k : ℕ} (hc : IsPullbackChain f M k)
    {U₀ : TopologicalSpace.Opens (M 0).carrier} [SecondCountableTopology U₀]
    (hU₀ : ∀ y ∈ compDomain f A M k, compMap f M k y ∈ U₀) (p₀ : U₀)
    {N : Set U₀} (hN : IsAreaNull N) :
    IsAreaNull (compDomain f A M k ∩ compMapU f M k U₀ p₀ ⁻¹' N) := by
  have hN' : IsAreaNull (Subtype.val '' N) := hN.image
    (fun (p : U₀) (_ : p ∈ univ) =>
      (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
    (subset_univ N)
  refine (hN'.preimage_compMap hf hAc hsing hA hc).mono ?_
  rintro y ⟨hy, hNy⟩
  exact ⟨hy, compMapU f M k U₀ p₀ y, hNy, compMapU_val (hU₀ y hy)⟩

/-- The lifted flat coefficient divided by the background coefficient is bounded locally
on the composite domain. -/
theorem exists_open_qRatio_bound_compDomain {A : Set S} (hf : Continuous f.map) (hAc : IsClosed A)
    {M : ℕ → MarkedStructure S} {k : ℕ} (hc : IsPullbackChain f M k)
    {U₀ : TopologicalSpace.Opens (M 0).carrier} (p₀ : U₀)
    (hU₀ : ∀ y ∈ compDomain f A M k, compMap f M k y ∈ U₀)
    {q : U₀ → ℂ → ℂ} (hq : IsHolQuadDiff q)
    {ψ : PartitionOfUnity (M k).carrier (M k).carrier}
    (hψ : ψ.IsSubordinate fun i => (chartAt ℂ i).source)
    {y : (M k).carrier} (hy : y ∈ compDomain f A M k) :
    ∃ (C : ℝ) (O : Set (M k).carrier), 0 < C ∧ IsOpen O ∧ y ∈ O ∧
      O ⊆ compDomain f A M k ∧
      ∀ p ∈ O, qRatio ψ (liftQD q (compMapU f M k U₀ p₀)) p ≤ C := by
  let D := compDomain f A M k
  let R := qRatio ψ (liftQD q (compMapU f M k U₀ p₀))
  have hDo : IsOpen D := isOpen_compDomain hf hAc M k
  have hR : ContinuousOn R D := fun p hp => by
    have he : ∀ᶠ z in 𝓝 p, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (compMapU f M k U₀ p₀) z := by
      filter_upwards [hDo.mem_nhds hp] with z hz
      exact mdifferentiableAt_compMapU hc p₀ hz.1 (hU₀ z hz)
    exact (continuousAt_qRatio_liftQD hψ hq he).continuousWithinAt
  let C := |R y| + 1
  refine ⟨C, D ∩ R ⁻¹' Iio C, by dsimp [C]; positivity, hR.isOpen_inter_preimage hDo isOpen_Iio,
    ⟨hy, (le_abs_self _).trans_lt (by dsimp [C]; linarith)⟩, inter_subset_left,
    fun p hp => le_of_lt (show R p < C from hp.2)⟩

end Thurston
