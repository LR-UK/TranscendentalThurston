module

public import Thurston.Cylinder.RayAssembly
public import Thurston.Cylinder.ExteriorConformal
public import Thurston.Cylinder.AnnulusQC
public import Thurston.Cylinder.AreaClause
public import Thurston.Cylinder.BadSet
public import Thurston.Cylinder.CompMapU
public import Thurston.Cylinder.AuxDensity

@[expose] public section

/-! # The area clause on the ray (assembly)

For the inverse-marked testing annulus `F = R_k⁻¹ ∘ e` on the depth-`k` surface `Y = M₀ k`, the
annulus area of `ρ_A` is at most `(e^{2t} + 1) · area ρ`: split along `V = φ_k⁰(D_k)` (the image of
the domain of `f^k`, open), with the local stretch form on `V` off the bad set
`B = φ_k⁰{x ∈ D_k | f^k x ∈ A} ∪ {regular-domain points over zeros of q}`
(`exists_local_stretch_form_ray`), and a.e. conformality off `V` (`isConformalAEOn_relMarking`
for the swapped chains, `ae_conformal_pref`). The countability of `B` is a hypothesis here
(`countable_iteratePreimage`, `zeros_countable_of_secondCountable`).

* `area_clause_ray`, `countable_badSet_ray` (discharges its countability hypothesis),
  `area_bound_of_densityArea`, `area_clause_testing` (the area clause for a testing annulus).
-/

open Set Filter Topology MeasureTheory LiZhongQC
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

universe u

variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S]
  {f : SurfaceDynamics.LocalMap S}

/-- The area bound on the ray with separate reference areas on the iterate domain and exterior. -/
theorem area_clause_ray_regions {A : Set S} (hf : Continuous f.map) (hAc : IsClosed A)
    (hsing : f.singularValues ⊆ A) (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    (hcount : ((f.source : Set S) ∩ f.totalize ⁻¹' A).Countable)
    {M₀ M₁ : ℕ → MarkedStructure S} {k : ℕ} (hc₀ : IsPullbackChain f M₀ k)
    (hc₁ : IsPullbackChain f M₁ k) {U₀ : TopologicalSpace.Opens (M₀ 0).carrier}
    {U₁ : TopologicalSpace.Opens (M₁ 0).carrier} {TU : U₀ ≃ₜ U₁}
    (hTU : ∀ x : U₀, ((TU x : U₁) : (M₁ 0).carrier) =
      ((M₀ 0).marking.symm.trans (M₁ 0).marking) x)
    {q : U₀ → ℂ → ℂ} {q' : U₁ → ℂ → ℂ} {kk t : ℝ} (hq : LiZhongQC.IsHolQuadDiff q)
    (hT : LiZhongQC.IsTeichmullerMap TU q q' kk) (hK : (1 + kk) / (1 - kk) = Real.exp (2 * t))
    (ht : 0 ≤ t)
    (hU₀ : ∀ y ∈ compDomain f A M₀ k, compMap f M₀ k y ∈ U₀)
    {e : ℂ → (M₁ k).carrier} {r₁ r₂ : ℝ} (he_inj : InjOn e (LiZhongQC.annulus r₁ r₂))
    (he_holo : ∀ z ∈ LiZhongQC.annulus r₁ r₂, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e z)
    (hB : (LiZhongQC.annulus r₁ r₂ ∩
      (fun z => ((M₀ k).marking.symm.trans (M₁ k).marking).symm (e z)) ⁻¹'
        ((M₀ k).marking '' {x | x ∈ f.iterateDomain k ∧ f.totalize^[k] x ∈ A} ∪
          {y | ∃ hy : y ∈ compDomain f A M₀ k,
            q ⟨compMap f M₀ k y, hU₀ y hy⟩ (chartAt ℂ (⟨compMap f M₀ k y, hU₀ y hy⟩ : U₀)
              ⟨compMap f M₀ k y, hU₀ y hy⟩) = 0})).Countable)
    {ρ : (M₀ k).carrier → ℂ → ℝ≥0∞} (hρe : IsExactDensityFamily ρ)
    {x : ℕ → (M₀ k).carrier} {P : ℕ → Set (M₀ k).carrier} (hP : IsChartPartition _ x P) :
    let V := (M₀ k).marking '' f.iterateDomain k
    ∫⁻ z in LiZhongQC.annulus r₁ r₂,
        annulusCoeff ρ (fun z => ((M₀ k).marking.symm.trans (M₁ k).marking).symm (e z)) z ^ 2 ≤
      ENNReal.ofReal (Real.exp (2 * t)) *
          (∑' i, ∫⁻ w in chartAt ℂ (x i) '' (P i ∩ V), ρ (x i) w ^ 2) +
        ∑' i, ∫⁻ w in chartAt ℂ (x i) '' (P i ∩ Vᶜ), ρ (x i) w ^ 2 := by
  dsimp only
  set Φ := (M₀ k).marking.symm.trans (M₁ k).marking with hΦ
  set F : ℂ → (M₀ k).carrier := fun z => Φ.symm (e z) with hF
  have hec : ContinuousOn e (LiZhongQC.annulus r₁ r₂) := fun z hz =>
    (he_holo z hz).continuousAt.continuousWithinAt
  have hFc : ContinuousOn F (LiZhongQC.annulus r₁ r₂) := Φ.symm.continuous.comp_continuousOn hec
  have hFinj : InjOn F (LiZhongQC.annulus r₁ r₂) := fun a ha b hb hab =>
    he_inj ha hb (Φ.symm.injective hab)
  set V : Set (M₀ k).carrier := (M₀ k).marking '' f.iterateDomain k with hV
  have hVo : IsOpen V := (M₀ k).marking.isOpenMap _ (f.isOpen_iterateDomain hf k)
  refine lintegral_annulusCoeff_sq_le_regions_of_split hρe hP (LiZhongQC.isOpen_annulus _ _) hFc
    hFinj hVo hB ht ?_ ?_
  · -- the stretch form on `V` off the bad set
    rintro z ⟨hzA, hzV⟩ hzB
    obtain ⟨x₀, hx₀, hx₀F⟩ := hzV
    have hxA : f.totalize^[k] x₀ ∉ A := fun h => hzB (Or.inl ⟨x₀, ⟨hx₀, h⟩, hx₀F⟩)
    have hy : F z ∈ compDomain f A M₀ k := by
      show (M₀ k).marking.symm (F z) ∈ {x | x ∈ f.iterateDomain k ∧ f.totalize^[k] x ∉ A}
      rw [← hx₀F, Homeomorph.symm_apply_apply]
      exact ⟨hx₀, hxA⟩
    have hreg : q ⟨compMap f M₀ k (F z), hU₀ _ hy⟩
        (chartAt ℂ (⟨compMap f M₀ k (F z), hU₀ _ hy⟩ : U₀) ⟨compMap f M₀ k (F z), hU₀ _ hy⟩) ≠ 0 :=
      fun h0 => hzB (Or.inr ⟨hy, h0⟩)
    exact exists_local_stretch_form_ray hf hAc hsing hA hc₀ hc₁ hTU hq hT hK (he_holo z hzA) hy
      rfl hreg
  · -- conformality off `V`
    obtain ⟨K, hKqc⟩ := (M₁ k).isQuasiconformal.symm.trans (M₀ k).isQuasiconformal
    have hconf := isConformalAEOn_relMarking_of_sing hf hAc hsing hcount k hc₁ hc₀
    have h := ae_conformal_pref (h := (M₁ k).marking.symm.trans (M₀ k).marking) hKqc hconf
      he_inj he_holo
    filter_upwards [h] with z hz hzV
    have hsymm : (M₁ k).marking.symm.trans (M₀ k).marking = Φ.symm := by
      ext y; rfl
    have hmem : e z ∈ (M₁ k).marking '' (f.iterateDomain k)ᶜ := by
      refine ⟨(M₁ k).marking.symm (e z), fun hD => hzV.2 ⟨_, hD, ?_⟩, by simp⟩
      rfl
    have := hz hzV.1 hmem
    rwa [hsymm] at this


/-- The ray area bound using the total reference area. -/
theorem area_clause_ray {A : Set S} (hf : Continuous f.map) (hAc : IsClosed A)
    (hsing : f.singularValues ⊆ A) (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    (hcount : ((f.source : Set S) ∩ f.totalize ⁻¹' A).Countable)
    {M₀ M₁ : ℕ → MarkedStructure S} {k : ℕ} (hc₀ : IsPullbackChain f M₀ k)
    (hc₁ : IsPullbackChain f M₁ k) {U₀ : TopologicalSpace.Opens (M₀ 0).carrier}
    {U₁ : TopologicalSpace.Opens (M₁ 0).carrier} {TU : U₀ ≃ₜ U₁}
    (hTU : ∀ x : U₀, ((TU x : U₁) : (M₁ 0).carrier) =
      ((M₀ 0).marking.symm.trans (M₁ 0).marking) x)
    {q : U₀ → ℂ → ℂ} {q' : U₁ → ℂ → ℂ} {kk t : ℝ} (hq : LiZhongQC.IsHolQuadDiff q)
    (hT : LiZhongQC.IsTeichmullerMap TU q q' kk) (hK : (1 + kk) / (1 - kk) = Real.exp (2 * t))
    (ht : 0 ≤ t)
    (hU₀ : ∀ y ∈ compDomain f A M₀ k, compMap f M₀ k y ∈ U₀)
    {e : ℂ → (M₁ k).carrier} {r₁ r₂ : ℝ} (he_inj : InjOn e (LiZhongQC.annulus r₁ r₂))
    (he_holo : ∀ z ∈ LiZhongQC.annulus r₁ r₂, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e z)
    (hB : (LiZhongQC.annulus r₁ r₂ ∩
      (fun z => ((M₀ k).marking.symm.trans (M₁ k).marking).symm (e z)) ⁻¹'
        ((M₀ k).marking '' {x | x ∈ f.iterateDomain k ∧ f.totalize^[k] x ∈ A} ∪
          {y | ∃ hy : y ∈ compDomain f A M₀ k,
            q ⟨compMap f M₀ k y, hU₀ y hy⟩ (chartAt ℂ (⟨compMap f M₀ k y, hU₀ y hy⟩ : U₀)
              ⟨compMap f M₀ k y, hU₀ y hy⟩) = 0})).Countable)
    {ρ : (M₀ k).carrier → ℂ → ℝ≥0∞} (hρe : IsExactDensityFamily ρ) (hρ : IsDensityFamily ρ)
    {x : ℕ → (M₀ k).carrier} {P : ℕ → Set (M₀ k).carrier} (hP : IsChartPartition _ x P) :
    ∫⁻ z in LiZhongQC.annulus r₁ r₂,
        annulusCoeff ρ (fun z => ((M₀ k).marking.symm.trans (M₁ k).marking).symm (e z)) z ^ 2 ≤
      (ENNReal.ofReal (Real.exp (2 * t)) + 1) * densityArea ρ := by
  exact (area_clause_ray_regions hf hAc hsing hA hcount hc₀ hc₁ hTU hq hT hK ht hU₀
    he_inj he_holo hB hρe hP).trans (regional_densityArea_le_total hρ hP _ _)

/-- The exceptional part of the marked iterate domain is countable: the iterate
preimages of the finite marks are countable (`countable_iteratePreimage`), and so are the points of
the regular domain over zeros of `q` (countably many zeros on the connected second-countable `U₀`,
`zeros_countable_of_secondCountable`, and countable fibres of the covering `compMap`). -/
theorem countable_badSet_base_ray [T2Space S] [SecondCountableTopology S] {A : Set S} (hAfin : A.Finite)
    (hf : Continuous f.map) (hsing : f.singularValues ⊆ A)
    (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    (hcount : ((f.source : Set S) ∩ f.totalize ⁻¹' A).Countable)
    {M₀ : ℕ → MarkedStructure S} {k : ℕ} {U₀ : TopologicalSpace.Opens (M₀ 0).carrier}
    [ConnectedSpace U₀] (hU₀ : ∀ y ∈ compDomain f A M₀ k, compMap f M₀ k y ∈ U₀)
    {q : U₀ → ℂ → ℂ} (hq : LiZhongQC.IsHolQuadDiff q) (hqne : q ≠ 0) :
    ((M₀ k).marking '' {x | x ∈ f.iterateDomain k ∧ f.totalize^[k] x ∈ A} ∪
      {y | ∃ hy : y ∈ compDomain f A M₀ k,
        q ⟨compMap f M₀ k y, hU₀ y hy⟩ (chartAt ℂ (⟨compMap f M₀ k y, hU₀ y hy⟩ : U₀)
          ⟨compMap f M₀ k y, hU₀ y hy⟩) = 0}).Countable := by
  haveI : SecondCountableTopology (M₀ k).carrier := (M₀ k).marking.symm.secondCountableTopology
  haveI : SecondCountableTopology (M₀ 0).carrier := (M₀ 0).marking.symm.secondCountableTopology
  have hC1 : ((M₀ k).marking '' {x | x ∈ f.iterateDomain k ∧ f.totalize^[k] x ∈ A}).Countable :=
    (countable_iteratePreimage hAfin.countable hcount (isLocalHomeomorphOn_regDomain hsing) k).image _
  have hZ := zeros_countable_of_secondCountable hq hqne
  have cov := isCoveringMap_compMap hAfin hf hsing hA M₀ k
  have hloc := isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.1 cov.isLocalHomeomorph
  set Z' : Set ↥((M₀ 0).marking '' A)ᶜ :=
    Subtype.val ⁻¹' (Subtype.val '' {z₀ : U₀ | q z₀ (chartAt ℂ z₀ z₀) = 0}) with hZ'
  have hZ'c : Z'.Countable :=
    MapsTo.countable_of_injOn (f := Subtype.val) (fun w hw => hw) Subtype.val_injective.injOn
      (hZ.image Subtype.val)
  have hC2 := (IsLocalHomeomorphOn.countable_inter_preimage hloc hZ'c).image
    (Subtype.val : compDomain f A M₀ k → _)
  have hsub2 : {y | ∃ hy : y ∈ compDomain f A M₀ k,
      q ⟨compMap f M₀ k y, hU₀ y hy⟩ (chartAt ℂ (⟨compMap f M₀ k y, hU₀ y hy⟩ : U₀)
        ⟨compMap f M₀ k y, hU₀ y hy⟩) = 0} ⊆ Subtype.val '' (univ ∩ (MapsTo.restrict
          (compMap f M₀ k) (compDomain f A M₀ k) _ (mapsTo_compMap M₀ k)) ⁻¹' Z') := by
    rintro y ⟨hy, h0⟩
    exact ⟨⟨y, hy⟩, ⟨mem_univ _, ⟨⟨compMap f M₀ k y, hU₀ y hy⟩, h0, rfl⟩⟩, rfl⟩
  exact hC1.union (hC2.mono hsub2)

/-- The exceptional set pulled back by an injective testing chart is countable. -/
theorem countable_badSet_ray [T2Space S] [SecondCountableTopology S] {A : Set S} (hAfin : A.Finite)
    (hf : Continuous f.map) (hsing : f.singularValues ⊆ A)
    (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    (hcount : ((f.source : Set S) ∩ f.totalize ⁻¹' A).Countable)
    {M₀ : ℕ → MarkedStructure S} {k : ℕ} {U₀ : TopologicalSpace.Opens (M₀ 0).carrier}
    [ConnectedSpace U₀] (hU₀ : ∀ y ∈ compDomain f A M₀ k, compMap f M₀ k y ∈ U₀)
    {q : U₀ → ℂ → ℂ} (hq : LiZhongQC.IsHolQuadDiff q) (hqne : q ≠ 0)
    {F : ℂ → (M₀ k).carrier} {D : Set ℂ} (hinj : InjOn F D) :
    (D ∩ F ⁻¹' ((M₀ k).marking '' {x | x ∈ f.iterateDomain k ∧ f.totalize^[k] x ∈ A} ∪
      {y | ∃ hy : y ∈ compDomain f A M₀ k,
        q ⟨compMap f M₀ k y, hU₀ y hy⟩ (chartAt ℂ (⟨compMap f M₀ k y, hU₀ y hy⟩ : U₀)
          ⟨compMap f M₀ k y, hU₀ y hy⟩) = 0})).Countable := by
  exact MapsTo.countable_of_injOn (f := F) (fun z hz => hz.2) (hinj.mono inter_subset_left)
    (countable_badSet_base_ray hAfin hf hsing hA hcount hU₀ hq hqne)

/-- Outside the regular covering locus, the marked iterate domain has only countably many
points. These are fibres over marks and fibres over zeros of the differential. -/
theorem countable_sdiff_regular_ray [T2Space S] [SecondCountableTopology S] {A : Set S}
    (hAfin : A.Finite) (hf : Continuous f.map) (hsing : f.singularValues ⊆ A)
    (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    (hcount : ((f.source : Set S) ∩ f.totalize ⁻¹' A).Countable)
    {M₀ : ℕ → MarkedStructure S} {k : ℕ} {U₀ : TopologicalSpace.Opens (M₀ 0).carrier}
    [ConnectedSpace U₀] (hU₀ : ∀ y ∈ compDomain f A M₀ k, compMap f M₀ k y ∈ U₀)
    (p₀ : U₀) {q : U₀ → ℂ → ℂ} (hq : IsHolQuadDiff q) (hqne : q ≠ 0) :
    ((M₀ k).marking '' f.iterateDomain k \
      (compDomain f A M₀ k ∩ compMapU f M₀ k U₀ p₀ ⁻¹' {x | IsRegularPoint q x})).Countable := by
  refine (countable_badSet_base_ray hAfin hf hsing hA hcount hU₀ hq hqne).mono ?_
  rintro _ ⟨⟨x, hx, rfl⟩, hn⟩
  by_cases hmark : f.totalize^[k] x ∈ A
  · exact Or.inl ⟨x, ⟨hx, hmark⟩, rfl⟩
  · have hd : (M₀ k).marking x ∈ compDomain f A M₀ k := by
      change (M₀ k).marking.symm ((M₀ k).marking x) ∈
        {x | x ∈ f.iterateDomain k ∧ f.totalize^[k] x ∉ A}
      rw [Homeomorph.symm_apply_apply]
      exact ⟨hx, hmark⟩
    have he : compMapU f M₀ k U₀ p₀ ((M₀ k).marking x) =
        ⟨compMap f M₀ k ((M₀ k).marking x), hU₀ _ hd⟩ := Subtype.ext (compMapU_val (hU₀ _ hd))
    have hz : ¬ IsRegularPoint q (compMapU f M₀ k U₀ p₀ ((M₀ k).marking x)) :=
      fun hr => hn ⟨hd, hr⟩
    rw [he] at hz
    exact Or.inr ⟨hd, not_ne_iff.mp hz⟩

/-- **The area clause in the form of `CylinderDensityHyp`**: `(e^{2t} + 1) · area ρ` with
`area ρ ≤ (√b + a)²` is `≤ e^{2t} (√b + a)² + C` for `C = (√b + a)²`. -/
theorem area_bound_of_densityArea {t b a : ℝ} {A Q : ℝ≥0∞}
    (hA : A ≤ (ENNReal.ofReal (Real.exp (2 * t)) + 1) * Q)
    (hQ : Q ≤ ENNReal.ofReal ((Real.sqrt b + a) ^ 2)) :
    A ≤ ENNReal.ofReal (Real.exp (2 * t) * (Real.sqrt b + a) ^ 2 + (Real.sqrt b + a) ^ 2) := by
  refine hA.trans ?_
  calc (ENNReal.ofReal (Real.exp (2 * t)) + 1) * Q
      ≤ (ENNReal.ofReal (Real.exp (2 * t)) + 1) * ENNReal.ofReal ((Real.sqrt b + a) ^ 2) := by
        gcongr
    _ = ENNReal.ofReal (Real.exp (2 * t) * (Real.sqrt b + a) ^ 2 + (Real.sqrt b + a) ^ 2) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (Real.exp_pos _).le zero_le_one,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

/-- The testing-annulus area bound with a time-independent exterior budget `C`. -/
theorem area_clause_testing_regions [T2Space S] [SecondCountableTopology S] {A : Set S} (hAfin : A.Finite)
    (hf : Continuous f.map) (hAc : IsClosed A)
    (hsing : f.singularValues ⊆ A) (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    (hcount : ((f.source : Set S) ∩ f.totalize ⁻¹' A).Countable)
    {M₀ M₁ : ℕ → MarkedStructure S} {k : ℕ} (hc₀ : IsPullbackChain f M₀ k)
    (hc₁ : IsPullbackChain f M₁ k) {U₀ : TopologicalSpace.Opens (M₀ 0).carrier} [ConnectedSpace U₀]
    {U₁ : TopologicalSpace.Opens (M₁ 0).carrier} {TU : U₀ ≃ₜ U₁}
    (hTU : ∀ x : U₀, ((TU x : U₁) : (M₁ 0).carrier) =
      ((M₀ 0).marking.symm.trans (M₁ 0).marking) x)
    {q : U₀ → ℂ → ℂ} {q' : U₁ → ℂ → ℂ} {kk t : ℝ} (hq : LiZhongQC.IsHolQuadDiff q) (hqne : q ≠ 0)
    (hT : LiZhongQC.IsTeichmullerMap TU q q' kk) (hK : (1 + kk) / (1 - kk) = Real.exp (2 * t))
    (ht : 0 ≤ t)
    (hU₀ : ∀ y ∈ compDomain f A M₀ k, compMap f M₀ k y ∈ U₀)
    {Vt : TopologicalSpace.Opens (M₁ k).carrier} (Ann : ConfAnnulus Vt)
    {ρ : (M₀ k).carrier → ℂ → ℝ≥0∞} (hρe : IsExactDensityFamily ρ)
    {x : ℕ → (M₀ k).carrier} {P : ℕ → Set (M₀ k).carrier} (hP : IsChartPartition _ x P) {b a C : ℝ}
    (hC : 0 ≤ C)
    (hρV : ∑' i, ∫⁻ w in chartAt ℂ (x i) '' (P i ∩ ((M₀ k).marking '' f.iterateDomain k)),
      ρ (x i) w ^ 2 ≤ ENNReal.ofReal ((Real.sqrt b + a) ^ 2))
    (hρE : ∑' i, ∫⁻ w in chartAt ℂ (x i) '' (P i ∩ ((M₀ k).marking '' f.iterateDomain k)ᶜ),
      ρ (x i) w ^ 2 ≤ ENNReal.ofReal C) :
    ∫⁻ z in Ann.dom,
        annulusCoeff ρ (fun z => ((M₀ k).marking.symm.trans (M₁ k).marking).symm (Ann.e z)) z ^ 2 ≤
      ENNReal.ofReal (Real.exp (2 * t) * (Real.sqrt b + a) ^ 2 + C) := by
  have he_inj : InjOn (fun z => (Ann.e z : (M₁ k).carrier)) (LiZhongQC.annulus Ann.r₁ Ann.r₂) :=
    fun a ha b hb hab => Ann.inj ha hb (Subtype.ext hab)
  have he_holo : ∀ z ∈ LiZhongQC.annulus Ann.r₁ Ann.r₂,
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z => (Ann.e z : (M₁ k).carrier)) z := fun z hz =>
    ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero).comp z (Ann.holo z hz)
  have hFinj : InjOn (fun z => ((M₀ k).marking.symm.trans (M₁ k).marking).symm (Ann.e z))
      (LiZhongQC.annulus Ann.r₁ Ann.r₂) := fun a ha b hb hab =>
    he_inj ha hb (((M₀ k).marking.symm.trans (M₁ k).marking).symm.injective hab)
  refine (area_clause_ray_regions hf hAc hsing hA hcount hc₀ hc₁ hTU hq hT hK ht hU₀
    he_inj he_holo (countable_badSet_ray hAfin hf hsing hA hcount hU₀ hq hqne hFinj) hρe hP).trans ?_
  refine (add_le_add (mul_le_mul_right hρV _) hρE).trans_eq ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_add (by positivity) hC]

/-- The planar testing density of an inverse-marked annulus is measurable. -/
theorem measurable_indicator_annulusCoeff_testing
    {M₀ M₁ : ℕ → MarkedStructure S} {k : ℕ}
    {Vt : TopologicalSpace.Opens (M₁ k).carrier} (Ann : ConfAnnulus Vt)
    {ρ : (M₀ k).carrier → ℂ → ℝ≥0∞} (hρ : IsDensityFamily ρ) (hρe : IsExactDensityFamily ρ)
    {x : ℕ → (M₀ k).carrier} {P : ℕ → Set (M₀ k).carrier} (hP : IsChartPartition _ x P) :
    Measurable (Ann.dom.indicator
      (annulusCoeff ρ (fun z => ((M₀ k).marking.symm.trans (M₁ k).marking).symm (Ann.e z)))) := by
  refine measurable_indicator_annulusCoeff hρe hρ.1 hP (LiZhongQC.isOpen_annulus _ _) ?_
  intro z hz
  exact ((((M₀ k).marking.symm.trans (M₁ k).marking).symm.continuous.comp
    continuous_subtype_val).continuousAt.comp (Ann.holo z hz).continuousAt).continuousWithinAt

/-- Regional area budgets on the regular covering locus give the ray's annulus area bound.
The countable omitted fibres contribute zero to the stretching area. -/
theorem area_clause_testing_regular [T2Space S] [SecondCountableTopology S] {A : Set S} (hAfin : A.Finite)
    (hf : Continuous f.map) (hAc : IsClosed A)
    (hsing : f.singularValues ⊆ A) (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    (hcount : ((f.source : Set S) ∩ f.totalize ⁻¹' A).Countable)
    {M₀ M₁ : ℕ → MarkedStructure S} {k : ℕ} (hc₀ : IsPullbackChain f M₀ k)
    (hc₁ : IsPullbackChain f M₁ k) {U₀ : TopologicalSpace.Opens (M₀ 0).carrier} [ConnectedSpace U₀]
    {U₁ : TopologicalSpace.Opens (M₁ 0).carrier} {TU : U₀ ≃ₜ U₁}
    (hTU : ∀ x : U₀, ((TU x : U₁) : (M₁ 0).carrier) =
      ((M₀ 0).marking.symm.trans (M₁ 0).marking) x)
    {q : U₀ → ℂ → ℂ} {q' : U₁ → ℂ → ℂ} {kk t : ℝ} (hq : LiZhongQC.IsHolQuadDiff q) (hqne : q ≠ 0)
    (hT : LiZhongQC.IsTeichmullerMap TU q q' kk) (hK : (1 + kk) / (1 - kk) = Real.exp (2 * t))
    (ht : 0 ≤ t)
    (hU₀ : ∀ y ∈ compDomain f A M₀ k, compMap f M₀ k y ∈ U₀)
    (p₀ : U₀) [MeasurableSpace (M₀ k).carrier] [BorelSpace (M₀ k).carrier]
    {Vt : TopologicalSpace.Opens (M₁ k).carrier} (Ann : ConfAnnulus Vt)
    {ρ : (M₀ k).carrier → ℂ → ℝ≥0∞} (hρe : IsExactDensityFamily ρ)
    {x : ℕ → (M₀ k).carrier} {P : ℕ → Set (M₀ k).carrier} (hP : IsChartPartition _ x P) {b a C : ℝ}
    (hC : 0 ≤ C)
    (hρV : chartDensityMeasure ρ x P
      (compDomain f A M₀ k ∩ compMapU f M₀ k U₀ p₀ ⁻¹' {x | IsRegularPoint q x}) ≤
        ENNReal.ofReal ((Real.sqrt b + a) ^ 2))
    (hρE : chartDensityMeasure ρ x P
      (compDomain f A M₀ k ∩ compMapU f M₀ k U₀ p₀ ⁻¹' {x | IsRegularPoint q x})ᶜ ≤
        ENNReal.ofReal C) :
    ∫⁻ z in Ann.dom,
        annulusCoeff ρ (fun z => ((M₀ k).marking.symm.trans (M₁ k).marking).symm (Ann.e z)) z ^ 2 ≤
      ENNReal.ofReal (Real.exp (2 * t) * (Real.sqrt b + a) ^ 2 + C) := by
  let V := compDomain f A M₀ k ∩ compMapU f M₀ k U₀ p₀ ⁻¹' {x | IsRegularPoint q x}
  let W := (M₀ k).marking '' f.iterateDomain k
  have hWV : V ⊆ W := by
    intro y hy
    exact ⟨(M₀ k).marking.symm y, hy.1.1, (M₀ k).marking.apply_symm_apply y⟩
  have hWo : IsOpen W := (M₀ k).marking.isOpenMap _ (f.isOpen_iterateDomain hf k)
  have hcount' : (W \ V).Countable :=
    countable_sdiff_regular_ray hAfin hf hsing hA hcount hU₀ p₀ hq hqne
  have : T2Space (M₀ k).carrier := (M₀ k).marking.t2Space
  have harea := chartDensityMeasure_eq_of_countable_sdiff ρ hP hWV hcount'
  apply area_clause_testing_regions hAfin hf hAc hsing hA hcount hc₀ hc₁ hTU hq hqne hT hK ht hU₀
    Ann hρe hP hC
  · rw [← chartDensityMeasure_apply ρ hP hWo.measurableSet, harea]
    exact hρV
  · rw [← chartDensityMeasure_apply ρ hP hWo.isClosed_compl.measurableSet]
    exact (measure_mono (compl_subset_compl.mpr hWV)).trans hρE

/-- **The area clause for a testing annulus** (in the form of `CylinderDensityHyp`): for a conformal
annulus `Ann` in an open subsurface of `Y_t = M₁ k` (the punctured surface) and an exact density
`ρ` on the base `Y = M₀ k` of area `≤ (√b + a)²`, the planar area of `ρ_A` for `R_k⁻¹ ∘ Ann.e` is
`≤ e^{2t} (√b + a)² + (√b + a)²` (`area_clause_ray`, `countable_badSet_ray`). -/
theorem area_clause_testing [T2Space S] [SecondCountableTopology S] {A : Set S} (hAfin : A.Finite)
    (hf : Continuous f.map) (hAc : IsClosed A)
    (hsing : f.singularValues ⊆ A) (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    (hcount : ((f.source : Set S) ∩ f.totalize ⁻¹' A).Countable)
    {M₀ M₁ : ℕ → MarkedStructure S} {k : ℕ} (hc₀ : IsPullbackChain f M₀ k)
    (hc₁ : IsPullbackChain f M₁ k) {U₀ : TopologicalSpace.Opens (M₀ 0).carrier} [ConnectedSpace U₀]
    {U₁ : TopologicalSpace.Opens (M₁ 0).carrier} {TU : U₀ ≃ₜ U₁}
    (hTU : ∀ x : U₀, ((TU x : U₁) : (M₁ 0).carrier) =
      ((M₀ 0).marking.symm.trans (M₁ 0).marking) x)
    {q : U₀ → ℂ → ℂ} {q' : U₁ → ℂ → ℂ} {kk t : ℝ} (hq : LiZhongQC.IsHolQuadDiff q) (hqne : q ≠ 0)
    (hT : LiZhongQC.IsTeichmullerMap TU q q' kk) (hK : (1 + kk) / (1 - kk) = Real.exp (2 * t))
    (ht : 0 ≤ t)
    (hU₀ : ∀ y ∈ compDomain f A M₀ k, compMap f M₀ k y ∈ U₀)
    {Vt : TopologicalSpace.Opens (M₁ k).carrier} (Ann : ConfAnnulus Vt)
    {ρ : (M₀ k).carrier → ℂ → ℝ≥0∞} (hρe : IsExactDensityFamily ρ) (hρ : IsDensityFamily ρ)
    {x : ℕ → (M₀ k).carrier} {P : ℕ → Set (M₀ k).carrier} (hP : IsChartPartition _ x P) {b a : ℝ}
    (hρa : densityArea ρ ≤ ENNReal.ofReal ((Real.sqrt b + a) ^ 2)) :
    ∫⁻ z in Ann.dom,
        annulusCoeff ρ (fun z => ((M₀ k).marking.symm.trans (M₁ k).marking).symm (Ann.e z)) z ^ 2 ≤
      ENNReal.ofReal (Real.exp (2 * t) * (Real.sqrt b + a) ^ 2 + (Real.sqrt b + a) ^ 2) := by
  have hregion (W : Set (M₀ k).carrier) :
      (∑' i, ∫⁻ w in chartAt ℂ (x i) '' (P i ∩ W), ρ (x i) w ^ 2) ≤
        ENNReal.ofReal ((Real.sqrt b + a) ^ 2) := by
    refine le_trans ?_ hρa
    rw [densityArea_eq_tsum hρ hP]
    exact tsum_le_tsum fun i => lintegral_mono_set (image_mono inter_subset_left)
  exact area_clause_testing_regions hAfin hf hAc hsing hA hcount hc₀ hc₁ hTU hq hqne hT hK ht
    hU₀ Ann hρe hP (sq_nonneg _) (hregion _) (hregion _)
end Thurston
