module

public import Thurston.Analysis.ConformalAE
public import Thurston.Teichmuller.Descent
public import TauCeti.Geometry.Manifold.Complex.Chart
public import TauCeti.Geometry.Manifold.Complex.Analytic

@[expose] public section

/-! # The Weyl descent property (D4–D5)

**Main theorem** (`weylDescentProperty`). Let `ψᵢ : S ≃ₜ Yᵢ` be quasiconformal markings,
conformal almost everywhere on `S ∖ W`, and `c' : Y₁ ≃ₜ Y₂` quasiconformal, holomorphic on an open
`U ⊆ Y₁`, with `c' = ψ₂ ∘ ψ₁⁻¹` on `Y₁ ∖ U` and `ψ₁⁻¹(Y₁ ∖ U) ∩ W` countable. Then `c'` is a
biholomorphism.

Consequently the descent theorem holds without the hypothesis `hD45`
(`MarkedStructure.Equiv.of_isMarkedPullback'`).

**Proof.** Fix `y ∈ Y₁` and write `F = e' ∘ c' ∘ e⁻¹` in the charts `e` at `y` and `e'` at `c' y`, on
its natural domain `Ω`. We show `∂_{z̄} F = 0` almost everywhere near each point `z₀ ∈ Ω`, and then
Weyl's lemma makes `F` holomorphic.
* If `e⁻¹ z₀ ∈ U`, then `F` is holomorphic near `z₀`.
* Otherwise let `x = ψ₁⁻¹(e⁻¹ z₀)`, `σ` the chart at `x`, and `B = e ∘ ψ₁ ∘ σ⁻¹`,
  `A = e' ∘ ψ₂ ∘ σ⁻¹`. These are holomorphic post-compositions of the local expressions of the
  `ψᵢ` at `x`, so `∂_{z̄} A = ∂_{z̄} B = 0` a.e. on `σ(S ∖ W)`. Hence
  `G = e' ∘ ψ₂ ∘ ψ₁⁻¹ ∘ e⁻¹ = A ∘ B⁻¹` has `∂_{z̄} G = 0` a.e. on `e(ψ₁(S ∖ W))` near `z₀`.
  Near `z₀`, almost every point `z` satisfies one of the following:
  - `e⁻¹ z ∈ U`, where `F` is holomorphic;
  - `e⁻¹ z ∉ U` and `ψ₁⁻¹(e⁻¹ z) ∉ W`, where `F z = G z`, so `F'(z) = G'(z)` a.e. (Royden);
  - otherwise `z` lies in the countable, hence null, set `e(ψ₁(ψ₁⁻¹(Y₁ ∖ U) ∩ W))`.

The inverse of the holomorphic homeomorphism `c'` is holomorphic, and holomorphic maps of
complex curves are `C^ω`.
-/

open Set Filter Topology MeasureTheory LiZhongQC TauCeti Function SurfaceDynamics
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Thurston

section Charts

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y]
  [ChartedSpace ℂ Y]

/-- A chart expression of a map holomorphic at `e⁻¹ z` is holomorphic at `z`. -/
theorem differentiableAt_chartExpr {φ : X → Y} {e : OpenPartialHomeomorph X ℂ}
    {e' : OpenPartialHomeomorph Y ℂ} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 Y) {z : ℂ} (hz : z ∈ chartDomain e e' φ)
    (hφ : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ (e.symm z)) :
    DifferentiableAt ℂ (chartExpr e e' φ) z := by
  have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (chartExpr e e' φ) z :=
    (((contMDiffAt_of_mem_maximalAtlas he' hz.2).mdifferentiableAt one_ne_zero).comp _ hφ).comp z
      ((contMDiffAt_symm_of_mem_maximalAtlas he hz.1).mdifferentiableAt one_ne_zero)
  exact mdifferentiableAt_iff_differentiableAt.1 h1

omit [ChartedSpace ℂ X] in
/-- **Change of target chart** keeps `∂_{z̄} = 0`: the chart change is a holomorphic
post-composition. -/
theorem dzbar_chartExpr_of_dzbar {f : X → Y} (hf : Continuous f) {σ : OpenPartialHomeomorph X ℂ}
    {κ e : OpenPartialHomeomorph Y ℂ} (hκ : κ ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 Y)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 Y) {w : ℂ} (hw1 : w ∈ chartDomain σ κ f)
    (hw2 : w ∈ chartDomain σ e f) (hd : DifferentiableAt ℝ (chartExpr σ κ f) w)
    (h0 : dzbar (chartExpr σ κ f) w = 0) :
    DifferentiableAt ℝ (chartExpr σ e f) w ∧ dzbar (chartExpr σ e f) w = 0 := by
  refine dzbar_eq_zero_of_eventuallyEq_comp (T := chartExpr κ e id) ?_ ?_ hd h0
  · filter_upwards [((isOpen_chartDomain hf σ κ).inter (isOpen_chartDomain hf σ e)).mem_nhds
      ⟨hw1, hw2⟩] with v hv
    show e (f (σ.symm v)) = e (id (κ.symm (κ (f (σ.symm v)))))
    rw [κ.left_inv hv.1.2]
    rfl
  · refine differentiableAt_chartExpr hκ he ⟨κ.map_source hw1.2, ?_⟩ mdifferentiableAt_id
    show κ.symm (κ (f (σ.symm w))) ∈ e.source
    rw [κ.left_inv hw1.2]
    exact hw2.2

/-- A map whose expression in the preferred charts at `x` is holomorphic at `x` is holomorphic
at `x`. -/
theorem mdifferentiableAt_of_differentiableAt_localExpr {f : X → Y} {x : X}
    (hc : ContinuousAt f x) (hF : DifferentiableAt ℂ (localExpr f x) (chartAt ℂ x x)) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x := by
  rw [mdifferentiableAt_iff]
  refine ⟨hc, ?_⟩
  simpa [writtenInExtChartAt, localExpr, Function.comp_def, mfld_simps] using
    hF.differentiableWithinAt

end Charts

section Main

variable {S Y₁ Y₂ : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S]
  [TopologicalSpace Y₁] [ChartedSpace ℂ Y₁] [IsManifold 𝓘(ℂ) 1 Y₁]
  [TopologicalSpace Y₂] [ChartedSpace ℂ Y₂] [IsManifold 𝓘(ℂ) 1 Y₂]

/-- **D4–D5, holomorphy.** Under the hypotheses of `WeylDescentProperty`, `c'` is holomorphic. -/
theorem mdifferentiable_of_weylDescent {ψ₁ : S ≃ₜ Y₁} {ψ₂ : S ≃ₜ Y₂} {W : Set S}
    {U : Set Y₁} {c' : Y₁ ≃ₜ Y₂}
    (hψ₁ : IsQuasiconformal ψ₁) (hψ₂ : IsQuasiconformal ψ₂)
    (hc₁ : IsConformalAEOn ψ₁ Wᶜ) (hc₂ : IsConformalAEOn ψ₂ Wᶜ)
    (hc' : IsQuasiconformal c') (hU : IsOpen U)
    (hhol : ∀ y ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) c' y)
    (hoff : ∀ y, y ∉ U → c' y = ψ₂ (ψ₁.symm y))
    (hcount : (ψ₁ ⁻¹' Uᶜ ∩ W).Countable) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c' := by
  intro y
  obtain ⟨K, hK⟩ := hc'
  obtain ⟨K₁, hK₁⟩ := hψ₁
  obtain ⟨K₂, hK₂⟩ := hψ₂
  set e := chartAt ℂ y with he_def
  set e' := chartAt ℂ (c' y) with he'_def
  have hem : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 Y₁ := IsManifold.chart_mem_maximalAtlas y
  have he'm : e' ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 Y₂ :=
    IsManifold.chart_mem_maximalAtlas (c' y)
  set F := chartExpr e e' c' with hFdef
  set Ω := chartDomain e e' c' with hΩdef
  have hF : IsKQC F Ω K := hK.2 y
  have hΩ : IsOpen Ω := hF.1
  -- the comparison map `G = e' ∘ ψ₂ ∘ ψ₁⁻¹ ∘ e⁻¹`
  set H : Y₁ ≃ₜ Y₂ := ψ₁.symm.trans ψ₂ with hHdef
  set G := chartExpr e e' H with hGdef
  have hG : IsKQC G (chartDomain e e' H) (K₁ * K₂) :=
    isKQC_chartExpr (hK₁.symm.trans hK₂) hem he'm
  -- the countable exceptional set
  set N : Set ℂ := e '' (ψ₁ '' (ψ₁ ⁻¹' Uᶜ ∩ W)) with hNdef
  have hN : volume N = 0 := ((hcount.image _).image _).measure_zero _
  have hNc : ∀ᵐ z ∂volume, z ∉ N := measure_eq_zero_iff_ae_notMem.1 hN
  -- `F` is holomorphic over `U`
  have hholF : ∀ z ∈ Ω, e.symm z ∈ U → DifferentiableAt ℂ F z := fun z hz hzU =>
    differentiableAt_chartExpr hem he'm hz (hhol _ hzU)
  have hloc : ∀ z₀ ∈ Ω \ ∅, ∃ V : Set ℂ, IsOpen V ∧ z₀ ∈ V ∧
      ∀ᵐ w ∂volume.restrict V, w ∈ Ω → dzbar F w = 0 := by
    intro z₀ hz₀
    have hz₀Ω : z₀ ∈ Ω := hz₀.1
    by_cases hz₀U : e.symm z₀ ∈ U
    · refine ⟨Ω ∩ (e.target ∩ e.symm ⁻¹' U), hΩ.inter (e.isOpen_inter_preimage_symm hU),
        ⟨hz₀Ω, hz₀Ω.1, hz₀U⟩, ?_⟩
      refine (ae_restrict_iff' (hΩ.inter (e.isOpen_inter_preimage_symm hU)).measurableSet).2
        (Eventually.of_forall fun w hw _ => ?_)
      exact dzbar_eq_zero_of_differentiableAt (hholF w hw.1 hw.2.2)
    -- the point `x ∈ S` and the charts there
    set p₀ := e.symm z₀ with hp₀
    set x := ψ₁.symm p₀ with hx
    set σ := chartAt ℂ x with hσ
    set κ₁ := chartAt ℂ (ψ₁ x) with hκ₁
    set κ₂ := chartAt ℂ (ψ₂ x) with hκ₂
    have hσm : σ ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 S := IsManifold.chart_mem_maximalAtlas x
    have hκ₁m : κ₁ ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 Y₁ :=
      IsManifold.chart_mem_maximalAtlas (ψ₁ x)
    have hκ₂m : κ₂ ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 Y₂ :=
      IsManifold.chart_mem_maximalAtlas (ψ₂ x)
    set B := chartExpr σ e ψ₁ with hBdef
    set A := chartExpr σ e' ψ₂ with hAdef
    set D := (chartDomain σ e ψ₁ ∩ chartDomain σ e' ψ₂) ∩
      (chartDomain σ κ₁ ψ₁ ∩ chartDomain σ κ₂ ψ₂) with hDdef
    have hD : IsOpen D := ((isOpen_chartDomain ψ₁.continuous σ e).inter
      (isOpen_chartDomain ψ₂.continuous σ e')).inter
      ((isOpen_chartDomain ψ₁.continuous σ κ₁).inter (isOpen_chartDomain ψ₂.continuous σ κ₂))
    have hψ₁x : ψ₁ x = p₀ := ψ₁.apply_symm_apply p₀
    have hψ₂x : ψ₂ x = c' p₀ := (hoff p₀ hz₀U).symm
    have hxσ : x ∈ σ.source := mem_chart_source ℂ x
    have hσx : σ x ∈ D := by
      have h1 : σ x ∈ σ.target := σ.map_source hxσ
      have h2 : σ.symm (σ x) = x := σ.left_inv hxσ
      refine ⟨⟨⟨h1, ?_⟩, ⟨h1, ?_⟩⟩, ⟨⟨h1, ?_⟩, ⟨h1, ?_⟩⟩⟩ <;>
        simp only [mem_preimage, h2]
      · rw [hψ₁x]; exact e.map_target hz₀Ω.1
      · rw [hψ₂x]; exact hz₀Ω.2
      · exact mem_chart_source ℂ (ψ₁ x)
      · exact mem_chart_source ℂ (ψ₂ x)
    have hB : IsKQC B D K₁ :=
      nx_isKQC_restrict (isKQC_chartExpr hK₁ hσm hem) hD fun w hw => hw.1.1
    have hA : IsKQC A D K₂ :=
      nx_isKQC_restrict (isKQC_chartExpr hK₂ hσm he'm) hD fun w hw => hw.1.2
    set E := σ.symm ⁻¹' Wᶜ with hEdef
    have hBE : ∀ᵐ w ∂volume, w ∈ D ∩ E → dzbar B w = 0 := by
      filter_upwards [(hc₁ x).ae_dzbar (hK₁.2 x)] with w hw hwDE
      have h := hw ⟨hwDE.1.2.1, hwDE.2⟩
      exact (dzbar_chartExpr_of_dzbar ψ₁.continuous hκ₁m hem hwDE.1.2.1 hwDE.1.1.1 h.1 h.2).2
    have hAE : ∀ᵐ w ∂volume, w ∈ D ∩ E → dzbar A w = 0 := by
      filter_upwards [(hc₂ x).ae_dzbar (hK₂.2 x)] with w hw hwDE
      have h := hw ⟨hwDE.1.2.2, hwDE.2⟩
      exact (dzbar_chartExpr_of_dzbar ψ₂.continuous hκ₂m he'm hwDE.1.2.2 hwDE.1.1.2 h.1 h.2).2
    have h4 := ae_dzbar_comp_invFunOn hA hB hAE hBE
    have hBD : IsOpen (B '' D) := isOpen_image_of_isKQC hB
    have hinj : InjOn B D := hB.2.2.1.2.1
    have hBG : B '' D ⊆ chartDomain e e' H := by
      rintro _ ⟨w, hw, rfl⟩
      refine ⟨e.map_source hw.1.1.2, ?_⟩
      show ψ₂ (ψ₁.symm (e.symm (e (ψ₁ (σ.symm w))))) ∈ e'.source
      rw [e.left_inv hw.1.1.2, ψ₁.symm_apply_apply]
      exact hw.1.2.2
    have hGG : EqOn (A ∘ invFunOn B D) G (B '' D) := by
      rintro _ ⟨w, hw, rfl⟩
      simp only [comp_apply]
      rw [hinj.leftInvOn_invFunOn hw]
      show e' (ψ₂ (σ.symm w)) = e' (ψ₂ (ψ₁.symm (e.symm (e (ψ₁ (σ.symm w))))))
      rw [e.left_inv hw.1.1.2, ψ₁.symm_apply_apply]
    set V := Ω ∩ B '' D with hVdef
    have hV : IsOpen V := hΩ.inter hBD
    have hz₀V : z₀ ∈ V := by
      refine ⟨hz₀Ω, σ x, hσx, ?_⟩
      show e (ψ₁ (σ.symm (σ x))) = z₀
      rw [σ.left_inv hxσ, hψ₁x]
      exact e.right_inv hz₀Ω.1
    have h5 := ae_fderiv_eq_of_isKQC (nx_isKQC_restrict hF hV inter_subset_left)
      (nx_isKQC_restrict hG hV fun z hz => hBG hz.2)
    refine ⟨V, hV, hz₀V, (ae_restrict_iff' hV.measurableSet).2 ?_⟩
    filter_upwards [h5, h4, hNc] with z h5 h4 hzN hzV _
    by_cases hzU : e.symm z ∈ U
    · exact dzbar_eq_zero_of_differentiableAt (hholF z hzV.1 hzU)
    have hzT : z ∈ e.target := hzV.1.1
    by_cases hzW : ψ₁.symm (e.symm z) ∈ W
    · exfalso
      refine hzN ⟨e.symm z, ⟨ψ₁.symm (e.symm z), ⟨?_, hzW⟩, ψ₁.apply_symm_apply _⟩,
        e.right_inv hzT⟩
      show ψ₁ (ψ₁.symm (e.symm z)) ∈ Uᶜ
      rw [ψ₁.apply_symm_apply]
      exact hzU
    have hFG : F z = G z := by
      show e' (c' (e.symm z)) = e' (ψ₂ (ψ₁.symm (e.symm z)))
      rw [hoff _ hzU]
    have hfd := h5 hzV hFG
    obtain ⟨w, hwD, rfl⟩ := hzV.2
    have hwE : B w ∈ B '' (D ∩ E) := by
      refine ⟨w, ⟨hwD, ?_⟩, rfl⟩
      have : ψ₁.symm (e.symm (B w)) = σ.symm w := by
        show ψ₁.symm (e.symm (e (ψ₁ (σ.symm w)))) = σ.symm w
        rw [e.left_inv hwD.1.1.2, ψ₁.symm_apply_apply]
      show σ.symm w ∉ W
      rw [← this]
      exact hzW
    have hev : A ∘ invFunOn B D =ᶠ[𝓝 (B w)] G :=
      hGG.eventuallyEq_of_mem (hBD.mem_nhds ⟨w, hwD, rfl⟩)
    have h6 : dzbar F (B w) = dzbar (A ∘ invFunOn B D) (B w) := by
      unfold dzbar
      rw [hfd, hev.fderiv_eq]
    rw [h6]
    exact h4 hwE
  have hae := s13x_ae_of_local (P := fun w => w ∈ Ω → dzbar F w = 0) measure_empty hloc
  have hdiff : DifferentiableOn ℂ F Ω := by
    refine differentiableOn_of_isKQC_of_ae_dzbar hF ?_
    filter_upwards [ae_imp_of_ae_restrict hae] with w hw hwΩ using hw hwΩ hwΩ
  have hyc : y ∈ e.source := mem_chart_source ℂ y
  have hy : e y ∈ Ω := by
    refine ⟨e.map_source hyc, ?_⟩
    show c' (e.symm (e y)) ∈ e'.source
    rw [e.left_inv hyc]
    exact mem_chart_source ℂ (c' y)
  exact mdifferentiableAt_of_differentiableAt_localExpr c'.continuous.continuousAt
    (hdiff.differentiableAt (hΩ.mem_nhds hy))

end Main

/-- **D4–D5 (Weyl descent)** holds. -/
theorem weylDescentProperty : WeylDescentProperty.{u} := by
  intro S Y₁ Y₂ _ _ _ _ _ _ _ _ _ ψ₁ ψ₂ W U c' hψ₁ hψ₂ hc₁ hc₂ hc' hU hhol hoff hcount
  have hmd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c' :=
    mdifferentiable_of_weylDescent hψ₁ hψ₂ hc₁ hc₂ hc' hU hhol hoff hcount
  have hsymm := c'.isHomeomorph.mdifferentiable_symm hmd
  have heq : ⇑(c'.isHomeomorph.homeomorph c').symm = c'.symm := by
    funext z
    apply c'.injective
    rw [c'.apply_symm_apply]
    exact (c'.isHomeomorph.homeomorph c').apply_symm_apply z
  rw [heq] at hsymm
  exact ⟨{ toEquiv := c'.toEquiv
           contMDiff_toFun := hmd.contMDiff
           contMDiff_invFun := hsymm.contMDiff }, fun _ => rfl⟩

/-- **Descent of the marked pullback** (§2, D1–D6), with D4–D5 discharged by
`weylDescentProperty`. -/
theorem MarkedStructure.Equiv.of_isMarkedPullback'
    {S : Type u} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ) ω S] {A : Set S} (hA : A.Finite) (f : LocalMap S)
    (hf : Continuous f.map) (hsing : f.singularValues ⊆ A)
    (hfwd : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    (hcount : ((f.source : Set S) ∩ f.totalize ⁻¹' A).Countable)
    {m₁ m₂ m₁' m₂' : MarkedStructure S} (h₁₂ : MarkedStructure.Equiv A m₁ m₂)
    (hpb₁ : IsMarkedPullback f m₁ m₁') (hpb₂ : IsMarkedPullback f m₂ m₂')
    (hhypX : IsHyperbolicCompl (m₁.marking '' A))
    (hhypY : ∀ p ∈ frontier (pbDomain f A m₁'), ∃ B : Set m₁'.carrier,
      p ∉ B ∧ Disjoint (pbDomain f A m₁') B ∧ IsHyperbolicCompl B) :
    MarkedStructure.Equiv A m₁' m₂' :=
  MarkedStructure.Equiv.of_isMarkedPullback hA f hf hsing hfwd hcount weylDescentProperty
    h₁₂ hpb₁ hpb₂ hhypX hhypY

end Thurston
