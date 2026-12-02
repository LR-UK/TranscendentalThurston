module

public import Thurston.Teichmuller.WeylDescent
public import Thurston.Teichmuller.PullbackExists
public import Thurston.Cylinder.CompositePullback
public import Thurston.PartialMap.IterateCovering
public import TauCeti.Analysis.Complex.Conformal.Inverse.Function
public import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
public import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section

/-! # Exterior conformality of the relative marking (Stage 5.2, step 1(b))

**Theorem** (`isConformalAEOn_trans`). Let `ψ₁ : S ≃ₜ Y₁` and `ψ₂ : S ≃ₜ Y₂` be quasiconformal and
conformal almost everywhere on a set `E ⊆ S`. Then the relative map `ψ₂ ∘ ψ₁⁻¹ : Y₁ ≃ₜ Y₂` is
conformal almost everywhere on `ψ₁(E)`.

For a marked pullback, `E = S ∖ W` and the two markings come from two marked structures over the
same `f`. This is the depth-one case of the exterior conformality of `R_k = φ_k^t ∘ (φ_k^0)⁻¹`.

**Proof.** This is the chart argument of `mdifferentiable_of_weylDescent` without the open set `U`.
Fix a point `z₀` of the natural domain of the chart expression `G` of `ψ₂ ∘ ψ₁⁻¹`. Let `x` be the
point of `S` over `z₀`. In charts at `x`, set `B = e ∘ ψ₁ ∘ σ⁻¹` and `A = e' ∘ ψ₂ ∘ σ⁻¹`, which have
`∂_{z̄} = 0` almost everywhere on `σ(E)`. Near `z₀` we have `G = A ∘ B⁻¹`, and
`ae_dzbar_comp_invFunOn` gives `∂_{z̄} G = 0` almost everywhere on `B(σ(E))`, which is the chart
image of `ψ₁(E)`. The local statements glue by a countable subcover (`s13x_ae_of_local`). The weak
derivative of `G` is its classical derivative almost everywhere (`ae_eq_fderiv_of_isKQC`).
-/

open Set Filter Topology MeasureTheory LiZhongQC TauCeti Function
open scoped Manifold ContDiff

universe u

noncomputable section

namespace Thurston

variable {S Y₁ Y₂ : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S]
  [TopologicalSpace Y₁] [ChartedSpace ℂ Y₁] [IsManifold 𝓘(ℂ) 1 Y₁]
  [TopologicalSpace Y₂] [ChartedSpace ℂ Y₂] [IsManifold 𝓘(ℂ) 1 Y₂]

/-- **The relative map of two markings conformal on `E` is conformal on `ψ₁(E)`.** -/
theorem isConformalAEOn_trans {ψ₁ : S ≃ₜ Y₁} {ψ₂ : S ≃ₜ Y₂} {E : Set S}
    (hψ₁ : IsQuasiconformal ψ₁) (hψ₂ : IsQuasiconformal ψ₂)
    (hE : IsClosed E) (hc₁ : IsConformalAEOn ψ₁ E) (hc₂ : IsConformalAEOn ψ₂ E) :
    IsConformalAEOn (ψ₁.symm.trans ψ₂) (ψ₁ '' E) := by
  intro y
  obtain ⟨K₁, hK₁⟩ := hψ₁
  obtain ⟨K₂, hK₂⟩ := hψ₂
  set H : Y₁ ≃ₜ Y₂ := ψ₁.symm.trans ψ₂ with hHdef
  set e := chartAt ℂ y with he_def
  set e' := chartAt ℂ (H y) with he'_def
  have hem : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 Y₁ := IsManifold.chart_mem_maximalAtlas y
  have he'm : e' ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 Y₂ :=
    IsManifold.chart_mem_maximalAtlas (H y)
  set G := chartExpr e e' H with hGdef
  set Ω := chartDomain e e' H with hΩdef
  have hG : IsKQC G Ω (K₁ * K₂) := isKQC_chartExpr (hK₁.symm.trans hK₂) hem he'm
  have hΩ : IsOpen Ω := hG.1
  -- local statement
  have hloc : ∀ z₀ ∈ Ω \ ∅, ∃ V : Set ℂ, IsOpen V ∧ z₀ ∈ V ∧
      ∀ᵐ w ∂volume.restrict V, w ∈ Ω → w ∈ e.symm ⁻¹' (ψ₁ '' E) → dzbar G w = 0 := by
    intro z₀ hz₀
    have hz₀Ω : z₀ ∈ Ω := hz₀.1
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
    have hψ₂x : ψ₂ x = H p₀ := rfl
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
    set E' := σ.symm ⁻¹' E with hE'def
    have hBE : ∀ᵐ w ∂volume, w ∈ D ∩ E' → dzbar B w = 0 := by
      filter_upwards [(hc₁ x).ae_dzbar (hK₁.2 x)] with w hw hwDE
      have h := hw ⟨hwDE.1.2.1, hwDE.2⟩
      exact (dzbar_chartExpr_of_dzbar ψ₁.continuous hκ₁m hem hwDE.1.2.1 hwDE.1.1.1 h.1 h.2).2
    have hAE : ∀ᵐ w ∂volume, w ∈ D ∩ E' → dzbar A w = 0 := by
      filter_upwards [(hc₂ x).ae_dzbar (hK₂.2 x)] with w hw hwDE
      have h := hw ⟨hwDE.1.2.2, hwDE.2⟩
      exact (dzbar_chartExpr_of_dzbar ψ₂.continuous hκ₂m he'm hwDE.1.2.2 hwDE.1.1.2 h.1 h.2).2
    have h4 := ae_dzbar_comp_invFunOn hA hB hAE hBE
    have hBD : IsOpen (B '' D) := isOpen_image_of_isKQC hB
    have hinj : InjOn B D := hB.2.2.1.2.1
    have hGG : EqOn (A ∘ invFunOn B D) G (B '' D) := by
      rintro _ ⟨w, hw, rfl⟩
      simp only [comp_apply]
      rw [hinj.leftInvOn_invFunOn hw]
      show e' (ψ₂ (σ.symm w)) = e' (ψ₂ (ψ₁.symm (e.symm (e (ψ₁ (σ.symm w))))))
      rw [e.left_inv hw.1.1.2, ψ₁.symm_apply_apply]
    have hz₀V : z₀ ∈ B '' D := by
      refine ⟨σ x, hσx, ?_⟩
      show e (ψ₁ (σ.symm (σ x))) = z₀
      rw [σ.left_inv hxσ, hψ₁x]
      exact e.right_inv hz₀Ω.1
    refine ⟨B '' D, hBD, hz₀V, (ae_restrict_iff' hBD.measurableSet).2 ?_⟩
    filter_upwards [h4] with z h4 hzV _ hzE
    obtain ⟨w, hwD, rfl⟩ := hzV
    have hwE : B w ∈ B '' (D ∩ E') := by
      refine ⟨w, ⟨hwD, ?_⟩, rfl⟩
      obtain ⟨s, hsE, hs⟩ := hzE
      have h1 : e.symm (B w) = ψ₁ (σ.symm w) := e.left_inv hwD.1.1.2
      rw [h1] at hs
      show σ.symm w ∈ E
      rw [← ψ₁.injective hs]
      exact hsE
    have hev : A ∘ invFunOn B D =ᶠ[𝓝 (B w)] G :=
      hGG.eventuallyEq_of_mem (hBD.mem_nhds ⟨w, hwD, rfl⟩)
    have h6 : dzbar G (B w) = dzbar (A ∘ invFunOn B D) (B w) := by
      unfold dzbar
      rw [hev.fderiv_eq]
    rw [h6]
    exact h4 hwE
  have hae := s13x_ae_of_local
    (P := fun w => w ∈ Ω → w ∈ e.symm ⁻¹' (ψ₁ '' E) → dzbar G w = 0) measure_empty hloc
  -- weak derivative
  have hP := hasWeakFDerivOn_partials_of_isKQC hG
  refine ⟨hΩ, _, hP, ?_⟩
  have hfd := ae_eq_fderiv_of_isKQC hG hP
  have hC : IsClosed (ψ₁ '' E) := (ψ₁.isClosed_image).2 hE
  have hO : IsOpen (Ω ∩ e.symm ⁻¹' (ψ₁ '' E)ᶜ) :=
    (e.continuousOn_symm.mono fun w (hw : w ∈ Ω) => hw.1).isOpen_inter_preimage hΩ hC.isOpen_compl
  have hmeas : MeasurableSet (Ω ∩ e.symm ⁻¹' (ψ₁ '' E)) := by
    have : Ω ∩ e.symm ⁻¹' (ψ₁ '' E) = Ω \ (Ω ∩ e.symm ⁻¹' (ψ₁ '' E)ᶜ) := by
      ext w; simp
    rw [this]; exact hΩ.measurableSet.diff hO.measurableSet
  change ∀ᵐ z ∂volume.restrict (Ω ∩ e.symm ⁻¹' (ψ₁ '' E)), _
  rw [ae_restrict_iff' hmeas]
  filter_upwards [hfd, ae_imp_of_ae_restrict hae] with w h1 h2 hw
  rw [(h1 hw.1).2]
  exact complexAntilinearPart_eq_zero_of_dzbar (h2 hw.1 hw.1 hw.2)

/-! ### Precomposition with a holomorphic injection -/

/-- **Precomposition with an injective holomorphic map keeps `∂_{z̄} = 0` almost everywhere.**
The exceptional set is the image of a null set under the holomorphic inverse, hence null. -/
theorem ae_dzbar_comp_holo {u h : ℂ → ℂ} {U F : Set ℂ} (hU : IsOpen U)
    (hh : DifferentiableOn ℂ h U) (hinj : InjOn h U)
    (hu : ∀ᵐ w ∂volume, w ∈ F → DifferentiableAt ℝ u w ∧ dzbar u w = 0) :
    ∀ᵐ z ∂volume, z ∈ U → h z ∈ F → DifferentiableAt ℝ (u ∘ h) z ∧ dzbar (u ∘ h) z = 0 := by
  set N := {w | ¬(w ∈ F → DifferentiableAt ℝ u w ∧ dzbar u w = 0)} with hN
  have hN0 : volume N = 0 := ae_iff.1 hu
  have hg : DifferentiableOn ℝ (invFunOn h U) (N ∩ h '' U) :=
    ((hh.invFunOn hU hinj).restrictScalars ℝ).mono inter_subset_right
  have h0 : volume (invFunOn h U '' (N ∩ h '' U)) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hg
      (measure_mono_null inter_subset_left hN0)
  rw [ae_iff]
  refine measure_mono_null ?_ h0
  intro z hz
  simp only [mem_ofPred_eq, not_imp] at hz
  obtain ⟨hzU, hzF, hbad⟩ := hz
  refine ⟨h z, ⟨?_, z, hzU, rfl⟩, hinj.leftInvOn_invFunOn hzU⟩
  intro himp
  obtain ⟨hd, hd0⟩ := himp hzF
  apply hbad
  have hhz : DifferentiableAt ℂ h z := hh.differentiableAt (hU.mem_nhds hzU)
  have hR := hhz.restrictScalars ℝ
  refine ⟨hd.comp z hR, ?_⟩
  rw [eq6_2_dzbar_comp hR hd, dzbar_eq_zero_of_differentiableAt hhz, hd0]
  ring

section Conj

variable {Z₁ Z₂ : Type*} [TopologicalSpace Z₁] [ChartedSpace ℂ Z₁] [IsManifold 𝓘(ℂ) 1 Z₁]
  [TopologicalSpace Z₂] [ChartedSpace ℂ Z₂] [IsManifold 𝓘(ℂ) 1 Z₂]

omit [IsManifold 𝓘(ℂ) 1 Y₁] [IsManifold 𝓘(ℂ) 1 Y₂] in
/-- **From almost-everywhere `∂_{z̄} = 0` to conformality almost everywhere** on a closed set. -/
theorem isConformalAEOn_of_ae {R : Y₁ ≃ₜ Y₂} (hR : IsQuasiconformal R) {X : Set Y₁}
    (hX : IsClosed X)
    (h : ∀ y, ∀ᵐ z ∂volume, z ∈ localDomain R y → (chartAt ℂ y).symm z ∈ X →
      dzbar (localExpr R y) z = 0) :
    IsConformalAEOn R X := by
  intro y
  obtain ⟨K, hK⟩ := hR
  set e := chartAt ℂ y with he_def
  set G := chartExpr e (chartAt ℂ (R y)) R with hGdef
  set Ω := chartDomain e (chartAt ℂ (R y)) R with hΩdef
  have hG : IsKQC G Ω K := hK.2 y
  have hΩ : IsOpen Ω := hG.1
  have hP := hasWeakFDerivOn_partials_of_isKQC hG
  refine ⟨hΩ, _, hP, ?_⟩
  have hfd := ae_eq_fderiv_of_isKQC hG hP
  have hO : IsOpen (Ω ∩ e.symm ⁻¹' Xᶜ) :=
    (e.continuousOn_symm.mono fun w (hw : w ∈ Ω) => hw.1).isOpen_inter_preimage hΩ hX.isOpen_compl
  have hmeas : MeasurableSet (Ω ∩ e.symm ⁻¹' X) := by
    have : Ω ∩ e.symm ⁻¹' X = Ω \ (Ω ∩ e.symm ⁻¹' Xᶜ) := by
      ext w; simp
    rw [this]; exact hΩ.measurableSet.diff hO.measurableSet
  change ∀ᵐ z ∂volume.restrict (Ω ∩ e.symm ⁻¹' X), _
  rw [ae_restrict_iff' hmeas]
  filter_upwards [hfd, h y] with w h1 h2 hw
  rw [(h1 hw.1).2]
  exact complexAntilinearPart_eq_zero_of_dzbar (h2 hw.1 hw.2)

/-- **Holomorphic conjugation.** Let `h₂ ∘ R = R' ∘ h₁` on an open set `O`, where `h₁` and `h₂` are
holomorphic and locally injective (at the relevant points), and let `R'` be conformal almost
everywhere on `F`. Then the chart expressions of `R` have `∂_{z̄} = 0` almost everywhere over
`O ∩ h₁⁻¹(F)`. -/
theorem ae_dzbar_localExpr_of_conj {R : Y₁ ≃ₜ Y₂} {R' : Z₁ ≃ₜ Z₂} (hR : IsQuasiconformal R)
    (hR' : IsQuasiconformal R') {F : Set Z₁} (hF : IsConformalAEOn R' F)
    {h₁ : Y₁ → Z₁} {h₂ : Y₂ → Z₂} {O : Set Y₁} (hO : IsOpen O)
    (hconj : ∀ p ∈ O, h₂ (R p) = R' (h₁ p))
    (hh₁ : ∀ p ∈ O, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) h₁ p)
    (hh₂ : ∀ p ∈ O, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) h₂ (R p))
    (hi₁ : ∀ p ∈ O, ∃ V ∈ 𝓝 p, InjOn h₁ V) (hi₂ : ∀ p ∈ O, ∃ V ∈ 𝓝 (R p), InjOn h₂ V)
    (y : Y₁) :
    ∀ᵐ z ∂volume, z ∈ localDomain R y → (chartAt ℂ y).symm z ∈ O ∩ h₁ ⁻¹' F →
      dzbar (localExpr R y) z = 0 := by
  obtain ⟨K, hK⟩ := hR
  obtain ⟨K', hK'⟩ := hR'
  rw [localDomain_eq_chartDomain, localExpr_eq_chartExpr]
  set e := chartAt ℂ y with he_def
  set e' := chartAt ℂ (R y) with he'_def
  have hem : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 Y₁ := IsManifold.chart_mem_maximalAtlas y
  have he'm : e' ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 Y₂ :=
    IsManifold.chart_mem_maximalAtlas (R y)
  set G := chartExpr e e' R with hGdef
  set Ω := chartDomain e e' R with hΩdef
  have hG : IsKQC G Ω K := isKQC_chartExpr hK hem he'm
  have hΩ : IsOpen Ω := hG.1
  have hGc : ContinuousOn G Ω := hG.2.2.1.1
  have hc₁ : ContinuousOn h₁ O := fun p hp => (hh₁ p hp).continuousAt.continuousWithinAt
  have hc₂ : ContinuousOn h₂ (R '' O) := by
    rintro _ ⟨p, hp, rfl⟩; exact (hh₂ p hp).continuousAt.continuousWithinAt
  have hRO : IsOpen (R '' O) := R.isOpenMap _ hO
  set Ω₁ := Ω ∩ (e.target ∩ e.symm ⁻¹' O) with hΩ₁def
  have hloc : ∀ z₀ ∈ Ω₁ \ ∅, ∃ V : Set ℂ, IsOpen V ∧ z₀ ∈ V ∧
      ∀ᵐ z ∂volume.restrict V, e.symm z ∈ h₁ ⁻¹' F → dzbar G z = 0 := by
    intro z₀ hz₀
    obtain ⟨hz₀Ω, -, hp₀O⟩ := hz₀.1
    set p₀ := e.symm z₀ with hp₀
    set q₀ := h₁ p₀ with hq₀
    set κ := chartAt ℂ q₀ with hκ
    set κ' := chartAt ℂ (R' q₀) with hκ'
    have hκm : κ ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 Z₁ := IsManifold.chart_mem_maximalAtlas q₀
    have hκ'm : κ' ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 Z₂ :=
      IsManifold.chart_mem_maximalAtlas (R' q₀)
    set G' := chartExpr κ κ' R' with hG'def
    set Ω' := chartDomain κ κ' R' with hΩ'def
    have hFae : ∀ᵐ w ∂volume, w ∈ Ω' ∩ κ.symm ⁻¹' F →
        DifferentiableAt ℝ G' w ∧ dzbar G' w = 0 :=
      (hF q₀).ae_dzbar (hK'.2 q₀)
    obtain ⟨V₁, hV₁, hinj₁⟩ := hi₁ p₀ hp₀O
    obtain ⟨V₂, hV₂, hinj₂⟩ := hi₂ p₀ hp₀O
    -- source side
    set O₁ := (O ∩ interior V₁) ∩ h₁ ⁻¹' (κ.source ∩ R' ⁻¹' κ'.source) with hO₁def
    have hO₁ : IsOpen O₁ := (hc₁.mono inter_subset_left).isOpen_inter_preimage
      (hO.inter isOpen_interior) (κ.open_source.inter (κ'.open_source.preimage R'.continuous))
    have hp₀O₁ : p₀ ∈ O₁ := ⟨⟨hp₀O, mem_interior_iff_mem_nhds.2 hV₁⟩,
      mem_chart_source ℂ q₀, mem_chart_source ℂ (R' q₀)⟩
    set U₁ := e.target ∩ e.symm ⁻¹' O₁ with hU₁def
    have hU₁ : IsOpen U₁ := e.isOpen_inter_preimage_symm hO₁
    set H₁ := chartExpr e κ h₁ with hH₁def
    have hH₁ : DifferentiableOn ℂ H₁ U₁ := fun z hz =>
      (differentiableAt_chartExpr hem hκm ⟨hz.1, hz.2.2.1⟩
        (hh₁ _ hz.2.1.1)).differentiableWithinAt
    have hiH₁ : InjOn H₁ U₁ := by
      intro a ha b hb hab
      have h1 : h₁ (e.symm a) = h₁ (e.symm b) := κ.injOn ha.2.2.1 hb.2.2.1 hab
      have h2 : e.symm a = e.symm b :=
        hinj₁ (interior_subset ha.2.1.2) (interior_subset hb.2.1.2) h1
      exact e.symm.injOn ha.1 hb.1 h2
    -- target side
    set O₂ := (R '' O ∩ interior V₂) ∩ h₂ ⁻¹' κ'.source with hO₂def
    have hO₂ : IsOpen O₂ := (hc₂.mono inter_subset_left).isOpen_inter_preimage
      (hRO.inter isOpen_interior) κ'.open_source
    set U₂ := e'.target ∩ e'.symm ⁻¹' O₂ with hU₂def
    have hU₂ : IsOpen U₂ := e'.isOpen_inter_preimage_symm hO₂
    set H₂ := chartExpr e' κ' h₂ with hH₂def
    have hH₂ : DifferentiableOn ℂ H₂ U₂ := by
      intro w hw
      obtain ⟨p, hp, hpw⟩ := hw.2.1.1
      have hd := hh₂ p hp
      rw [hpw] at hd
      exact (differentiableAt_chartExpr he'm hκ'm ⟨hw.1, hw.2.2⟩ hd).differentiableWithinAt
    have hiH₂ : InjOn H₂ U₂ := by
      intro a ha b hb hab
      have h1 : h₂ (e'.symm a) = h₂ (e'.symm b) := κ'.injOn ha.2.2 hb.2.2 hab
      have h2 : e'.symm a = e'.symm b :=
        hinj₂ (interior_subset ha.2.1.2) (interior_subset hb.2.1.2) h1
      exact e'.symm.injOn ha.1 hb.1 h2
    set T := invFunOn H₂ U₂ with hTdef
    have hT : DifferentiableOn ℂ T (H₂ '' U₂) := hH₂.invFunOn hU₂ hiH₂
    have hH₂U : IsOpen (H₂ '' U₂) := isOpen_image_of_differentiableOn_of_injOn hU₂ hH₂ hiH₂
    -- the window
    set W := (Ω ∩ U₁) ∩ (Ω ∩ G ⁻¹' U₂) with hWdef
    have hW : IsOpen W := (hΩ.inter hU₁).inter (hGc.isOpen_inter_preimage hΩ hU₂)
    have hz₀W : z₀ ∈ W := by
      refine ⟨⟨hz₀Ω, hz₀Ω.1, hp₀O₁⟩, hz₀Ω, ?_⟩
      have hRp : R p₀ ∈ e'.source := hz₀Ω.2
      refine ⟨e'.map_source hRp, ?_⟩
      show e'.symm (e' (R p₀)) ∈ O₂
      rw [e'.left_inv hRp]
      refine ⟨⟨mem_image_of_mem R hp₀O, mem_interior_iff_mem_nhds.2 hV₂⟩, ?_⟩
      show h₂ (R p₀) ∈ κ'.source
      rw [hconj p₀ hp₀O]
      exact mem_chart_source ℂ (R' q₀)
    have hGH : ∀ z ∈ W, G' (H₁ z) = H₂ (G z) := by
      intro z hz
      have hpO : e.symm z ∈ O := hz.1.2.2.1.1
      have hRp : R (e.symm z) ∈ e'.source := hz.1.1.2
      show κ' (R' (κ.symm (κ (h₁ (e.symm z))))) = κ' (h₂ (e'.symm (e' (R (e.symm z)))))
      rw [κ.left_inv hz.1.2.2.2.1, e'.left_inv hRp, hconj _ hpO]
    have hid : ∀ z ∈ W, G z = (T ∘ (G' ∘ H₁)) z := by
      intro z hz
      simp only [comp_apply]
      rw [hGH z hz]
      exact (hiH₂.leftInvOn_invFunOn hz.2.2).symm
    refine ⟨W, hW, hz₀W, (ae_restrict_iff' hW.measurableSet).2 ?_⟩
    filter_upwards [ae_dzbar_comp_holo hU₁ hH₁ hiH₁ hFae] with z hz hzW hzF
    have hzU₁ : z ∈ U₁ := hzW.1.2
    have hmem : H₁ z ∈ Ω' ∩ κ.symm ⁻¹' F := by
      refine ⟨⟨κ.map_source hzU₁.2.2.1, ?_⟩, ?_⟩
      · show R' (κ.symm (κ (h₁ (e.symm z)))) ∈ κ'.source
        rw [κ.left_inv hzU₁.2.2.1]; exact hzU₁.2.2.2
      · show κ.symm (κ (h₁ (e.symm z))) ∈ F
        rw [κ.left_inv hzU₁.2.2.1]; exact hzF
    obtain ⟨hd, hd0⟩ := hz hzU₁ hmem
    have hev : G =ᶠ[𝓝 z] T ∘ (G' ∘ H₁) :=
      Filter.eventually_of_mem (hW.mem_nhds hzW) fun w hw => hid w hw
    have hTd : DifferentiableAt ℂ T ((G' ∘ H₁) z) := by
      have hm : (G' ∘ H₁) z ∈ H₂ '' U₂ := ⟨G z, hzW.2.2, (hGH z hzW).symm⟩
      exact hT.differentiableAt (hH₂U.mem_nhds hm)
    exact (dzbar_eq_zero_of_eventuallyEq_comp hev hTd hd hd0).2
  have hae := s13x_ae_of_local (P := fun z => e.symm z ∈ h₁ ⁻¹' F → dzbar G z = 0)
    measure_empty hloc
  filter_upwards [ae_imp_of_ae_restrict hae] with z hz hzΩ hzX
  exact hz ⟨hzΩ, hzΩ.1, hzX.1⟩ hzX.2

end Conj

/-! ### Depth `k` -/

section Depth

open SurfaceDynamics

variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S]
  {f : LocalMap S}

omit [IsManifold 𝓘(ℂ) 1 S] in
/-- A marked representative is injective near the image of a point where `f` is a local
homeomorphism. -/
theorem exists_injOn_pbMap {W : Set S} (hloc : IsLocalHomeomorphOn f.totalize W)
    (m m' : MarkedStructure S) {x : S} (hx : x ∈ W) :
    ∃ V ∈ 𝓝 (m'.marking x), InjOn (pbMap f m m') V := by
  obtain ⟨e, hxe, he⟩ := hloc x hx
  refine ⟨m'.marking.symm ⁻¹' e.source, ?_, ?_⟩
  · refine m'.marking.symm.continuous.continuousAt.preimage_mem_nhds ?_
    rw [Homeomorph.symm_apply_apply]
    exact e.open_source.mem_nhds hxe
  · intro a ha b hb hab
    have h1 : f.totalize (m'.marking.symm a) = f.totalize (m'.marking.symm b) :=
      m.marking.injective hab
    rw [he] at h1
    exact m'.marking.symm.injective (e.injOn ha hb h1)

/-- **Exterior conformality of the relative marking at depth `k`.** For two pullback chains
`M₀`, `M₁` over the same `f`, the relative map `R_k = φ_k^1 ∘ (φ_k^0)⁻¹` is conformal almost
everywhere on `φ_k^0(S ∖ D_k)`, where `D_k` is the domain of `f^k`.

By induction on `k`, a point outside `D_{k+1}` either
- lies outside the source, where both markings are conformal (`isConformalAEOn_trans`);
- lies in the countable set `W ∩ f⁻¹(A)`, which is null; or
- lies in the regular domain with `f x ∉ D_k`. There `R_{k+1}` is conjugate to `R_k` by the two
  holomorphic, locally injective marked representatives (`ae_dzbar_localExpr_of_conj`). -/
theorem isConformalAEOn_relMarking {A : Set S} (hf : Continuous f.map) (hAc : IsClosed A)
    (hloc : IsLocalHomeomorphOn f.totalize (regDomain f A))
    (hcount : ((f.source : Set S) ∩ f.totalize ⁻¹' A).Countable)
    {M₀ M₁ : ℕ → MarkedStructure S} (k : ℕ) (h₀ : IsPullbackChain f M₀ k)
    (h₁ : IsPullbackChain f M₁ k) :
    IsConformalAEOn ((M₀ k).marking.symm.trans (M₁ k).marking)
      ((M₀ k).marking '' (f.iterateDomain k)ᶜ) := by
  induction k with
  | zero =>
    refine isConformalAEOn_of_ae ((M₀ 0).isQuasiconformal.symm.trans (M₁ 0).isQuasiconformal)
      (by simp) fun y => Eventually.of_forall fun z _ hz => ?_
    simp at hz
  | succ k ih =>
    have hpb₀ := h₀ k (Nat.lt_succ_self k)
    have hpb₁ := h₁ k (Nat.lt_succ_self k)
    have hR := (M₀ (k + 1)).isQuasiconformal.symm.trans (M₁ (k + 1)).isQuasiconformal
    have hR' := (M₀ k).isQuasiconformal.symm.trans (M₁ k).isQuasiconformal
    have hIH := ih (fun j hj => h₀ j (hj.trans (Nat.lt_succ_self k)))
      (fun j hj => h₁ j (hj.trans (Nat.lt_succ_self k)))
    set φ₀ := (M₀ (k + 1)).marking with hφ₀
    set φ₁ := (M₁ (k + 1)).marking with hφ₁
    -- outside the source
    have hext : IsConformalAEOn (φ₀.symm.trans φ₁) (φ₀ '' (f.source : Set S)ᶜ) :=
      isConformalAEOn_trans (M₀ (k + 1)).isQuasiconformal (M₁ (k + 1)).isQuasiconformal
        f.source.isOpen.isClosed_compl hpb₀.2 hpb₁.2
    -- the regular domain
    have hO : IsOpen (φ₀ '' regDomain f A) := φ₀.isOpenMap _ (isOpen_regDomain hf hAc)
    have hconj := fun y => ae_dzbar_localExpr_of_conj hR hR' hIH
      (h₁ := pbMap f (M₀ k) (M₀ (k + 1))) (h₂ := pbMap f (M₁ k) (M₁ (k + 1))) hO
      (by rintro _ ⟨x, -, rfl⟩; simp [pbMap, φ₀, φ₁])
      (by
        rintro _ ⟨x, hx, rfl⟩
        exact hpb₀.1.mdifferentiableAt ((φ₀.isOpenMap _ f.source.isOpen).mem_nhds
          ⟨x, hx.1, rfl⟩))
      (by
        rintro _ ⟨x, hx, rfl⟩
        have e1 : (φ₀.symm.trans φ₁) (φ₀ x) = φ₁ x := by simp
        rw [e1]
        exact hpb₁.1.mdifferentiableAt ((φ₁.isOpenMap _ f.source.isOpen).mem_nhds
          ⟨x, hx.1, rfl⟩))
      (by rintro _ ⟨x, hx, rfl⟩; exact exists_injOn_pbMap hloc _ _ hx)
      (by
        rintro _ ⟨x, hx, rfl⟩
        have e1 : (φ₀.symm.trans φ₁) (φ₀ x) = φ₁ x := by simp
        rw [e1]
        exact exists_injOn_pbMap hloc _ _ hx) y
    refine isConformalAEOn_of_ae hR
      ((φ₀.isClosed_image).2 (f.isOpen_iterateDomain hf (k + 1)).isClosed_compl) fun y => ?_
    obtain ⟨K, hK⟩ := hR
    have hC : volume (chartAt ℂ y '' (φ₀ '' ((f.source : Set S) ∩ f.totalize ⁻¹' A))) = 0 :=
      ((hcount.image _).image _).measure_zero _
    filter_upwards [(hext y).ae_dzbar (hK.2 y), hconj y,
      measure_eq_zero_iff_ae_notMem.1 hC] with z h1 h3 h2 hzΩ hzX
    obtain ⟨x, hx, hxz⟩ := hzX
    by_cases hxs : x ∈ f.source
    · by_cases hxA : f.totalize x ∈ A
      · exfalso
        apply h2
        refine ⟨φ₀ x, ⟨x, ⟨hxs, hxA⟩, rfl⟩, ?_⟩
        rw [hxz]
        exact (chartAt ℂ y).right_inv hzΩ.1
      · apply h3 hzΩ
        refine ⟨⟨x, ⟨hxs, hxA⟩, hxz⟩, ?_⟩
        rw [← hxz]
        refine ⟨f.totalize x, fun hD => hx (f.mem_iterateDomain_succ.2 ⟨hxs, hD⟩), ?_⟩
        simp [pbMap, φ₀]
    · exact (h1 ⟨hzΩ, x, hxs, hxz⟩).2

omit [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S] in
/-- Off the marks, `f` is a local homeomorphism: `singularValues ⊆ A`. -/
theorem isLocalHomeomorphOn_regDomain {A : Set S} (hsing : f.singularValues ⊆ A) :
    IsLocalHomeomorphOn f.totalize (regDomain f A) :=
  f.isLocalHomeomorphOn_totalize
    (f.isCoveringMapOn_compl_singularValues.mono (compl_subset_compl.2 hsing)).isLocalHomeomorphOn

/-- **`isConformalAEOn_relMarking` under the standing hypotheses** (`singularValues ⊆ A`). -/
theorem isConformalAEOn_relMarking_of_sing {A : Set S} (hf : Continuous f.map)
    (hAc : IsClosed A) (hsing : f.singularValues ⊆ A)
    (hcount : ((f.source : Set S) ∩ f.totalize ⁻¹' A).Countable)
    {M₀ M₁ : ℕ → MarkedStructure S} (k : ℕ) (h₀ : IsPullbackChain f M₀ k)
    (h₁ : IsPullbackChain f M₁ k) :
    IsConformalAEOn ((M₀ k).marking.symm.trans (M₁ k).marking)
      ((M₀ k).marking '' (f.iterateDomain k)ᶜ) :=
  isConformalAEOn_relMarking hf hAc (isLocalHomeomorphOn_regDomain hsing) hcount k h₀ h₁

end Depth

end Thurston
