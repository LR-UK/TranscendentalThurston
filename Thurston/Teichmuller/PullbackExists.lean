module

public import Thurston.Teichmuller.PullbackCoeff
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Thurston.Teichmuller.Descent

@[expose] public section

/-! # Existence of the marked pullback: composition and exterior conformality (steps 8a–8b)

* `IsLocallyKQCOn.comp`: post-composing a locally `K₁`-quasiconformal map with a
  `K₂`-quasiconformal homeomorphism gives a locally `K₁ K₂`-quasiconformal map.
* `isConformalAEOn_toSurface_pbData`: the marking of the pulled-back structure is conformal almost
  everywhere off `V`, since its dilatation `pbCoeff` vanishes there.
-/

universe u v w

open MeasureTheory Filter Set Function Complex LiZhongQC SurfaceDynamics
open scoped Topology ComplexConjugate Manifold ContDiff

noncomputable section

namespace Thurston

/-- `∂_{z̄} f = 0` makes the complex-antilinear part of the derivative vanish. -/
theorem complexAntilinearPart_eq_zero_of_dzbar {f : ℂ → ℂ} {z : ℂ} (h : dzbar f z = 0) :
    (fderiv ℝ f z).complexAntilinearPart = 0 := by
  have h0 : fderiv ℝ f z 1 + I * fderiv ℝ f z I = 0 := by
    unfold dzbar at h
    rcases div_eq_zero_iff.1 h with h | h
    · exact h
    · norm_num at h
  have h1 : (fderiv ℝ f z).complexAntilinearPart 1 = 0 := by
    rw [ContinuousLinearMap.complexAntilinearPart_apply]
    simp only [smul_eq_mul, mul_one]
    rw [h0, smul_zero]
  ext v
  have hv : v = v • (1 : ℂ) := by simp
  rw [hv, ContinuousLinearMap.map_smulₛₗ, h1, smul_zero]
  rfl

section Comp

variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S]
  {Y : Type v} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y]
  {Z : Type w} [TopologicalSpace Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) 1 Z]

/-- **Post-composition with a quasiconformal homeomorphism.** -/
theorem IsLocallyKQCOn.comp {K₁ K₂ : ℝ} {g : S → Y} {V : Set S} (hg : IsLocallyKQCOn K₁ g V)
    {φ : Y ≃ₜ Z} (hφ : IsKQuasiconformal K₂ φ) : IsLocallyKQCOn (K₁ * K₂) (φ ∘ g) V := by
  intro q hq
  obtain ⟨O, hOo, hqO, hOD, hOV, hE⟩ := hg q hq
  set ey := chartAt ℂ (g q) with hey
  set ez := chartAt ℂ (φ (g q)) with hez
  set E := chartExpr (chartAt ℂ q) ey g with hEdef
  have hP : IsKQC (chartExpr ey ez φ) (chartDomain ey ez φ) K₂ :=
    isKQC_chartExpr hφ (IsManifold.chart_mem_maximalAtlas (g q))
      (IsManifold.chart_mem_maximalAtlas (φ (g q)))
  have hEc : ContinuousOn E O := hE.2.2.1.1
  set O' := O ∩ E ⁻¹' chartDomain ey ez φ with hO'
  have hO'o : IsOpen O' := hEc.isOpen_inter_preimage hOo hP.1
  have hback : ∀ z ∈ O, ey.symm (E z) = g ((chartAt ℂ q).symm z) := fun z hz =>
    ey.left_inv (hOD hz).2
  refine ⟨O', hO'o, ⟨hqO, ?_⟩, fun z hz => ?_, fun _ ⟨z, hz, h⟩ => hOV ⟨z, hz.1, h⟩, ?_⟩
  · show E (chartAt ℂ q q) ∈ chartDomain ey ez φ
    refine ⟨ey.map_source (hOD hqO).2, ?_⟩
    simp only [mem_preimage]
    rw [hback _ hqO, (chartAt ℂ q).left_inv (mem_chart_source ℂ q)]
    exact mem_chart_source ℂ (φ (g q))
  · refine ⟨(hOD hz.1).1, ?_⟩
    have h := hz.2.2
    simp only [mem_preimage] at h ⊢
    rw [hback _ hz.1] at h
    exact h
  · have hEO' : IsKQC E O' K₁ := t3b_isKQC_restrict hE hO'o inter_subset_left
    have h := thm7_1_comp hEO' hP (by rintro _ ⟨z, hz, rfl⟩; exact hz.2)
    refine ad_isKQC_congr h fun z hz => ?_
    simp only [chartExpr, Function.comp_apply]
    rw [hback z hz.1]

end Comp

section Exterior

variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S]
  {Y : Type v} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y]

/-- **The pulled-back marking is conformal almost everywhere off `V`.** -/
theorem isConformalAEOn_toSurface_pbData {K : ℝ} (hK : 1 ≤ K) {G : S → Y} {V : Set S}
    (hV : IsOpen V) (hG : ContinuousOn G V) (hloc : IsLocallyKQCOn K G V) :
    IsConformalAEOn (BeltramiSurface.toSurface (pbData hK hV hG hloc)) Vᶜ := by
  set d := pbData hK hV hG hloc with hd
  intro x
  set F := localExpr (BeltramiSurface.toSurface d) x with hF
  have hqc : IsKQC F (localDomain (BeltramiSurface.toSurface d) x) d.K :=
    d.isKQuasiconformal_toSurface.2 x
  have hΩ := hqc.1
  have hW := hasWeakFDerivOn_partials_of_isKQC hqc
  refine ⟨hΩ, _, hW, ?_⟩
  have hset : localDomain (BeltramiSurface.toSurface d) x ∩ (chartAt ℂ x).symm ⁻¹' Vᶜ =
      localDomain (BeltramiSurface.toSurface d) x ∩ (vPart V x)ᶜ := by
    ext z
    simp only [mem_inter_iff, mem_preimage, mem_compl_iff, vPart, not_and]
    exact ⟨fun h => ⟨h.1, fun _ => h.2⟩, fun h => ⟨h.1, h.2 h.1.1⟩⟩
  rw [hset, ae_restrict_iff' (hΩ.measurableSet.inter (isOpen_vPart hV x).measurableSet.compl)]
  filter_upwards [ae_eq_fderiv_of_isKQC hqc hW, d.ae_complexDilatation_localExpr_toSurface x,
    ae_imp_of_ae_restrict (thm9_6_cor2_jacobian_pos hqc)] with z h1 h2 h3 hz
  obtain ⟨-, hP⟩ := h1 hz.1
  rw [hP]
  apply complexAntilinearPart_eq_zero_of_dzbar
  have hμ : complexDilatation F z = 0 := by
    rw [h2 hz.1]
    exact pbCoeff_of_not_mem hz.2
  rw [complexDilatation, div_eq_zero_iff] at hμ
  rcases hμ with h | h
  · exact h
  · have hJ := h3 hz.1
    rw [jacobian, h, norm_zero] at hJ
    nlinarith [sq_nonneg ‖dzbar F z‖]

end Exterior

section Removable

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  {Y : Type v} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y]

/-- In charts of the base points, holomorphy at `x` is complex differentiability of
`chartAt (F p) ∘ F ∘ (chartAt p)⁻¹` at `chartAt p x`. -/
theorem mdifferentiableAt_iff_chart {F : X → Y} {p x : X} (hx : x ∈ (chartAt ℂ p).source)
    (hFx : F x ∈ (chartAt ℂ (F p)).source) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F x ↔ ContinuousAt F x ∧
      DifferentiableAt ℂ (chartAt ℂ (F p) ∘ F ∘ (chartAt ℂ p).symm) (chartAt ℂ p x) := by
  rw [mdifferentiableAt_iff_of_mem_source hx hFx]
  simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, range_id, Function.comp_id, Function.id_comp,
    differentiableWithinAt_univ]

/-- **Removable singularities on Riemann surfaces.** A map continuous at `p` and holomorphic on a
punctured neighbourhood of `p` is holomorphic at `p`. -/
theorem mdifferentiableAt_of_punctured {F : X → Y} {p : X} (hc : ContinuousAt F p)
    (hd : ∀ᶠ x in 𝓝[≠] p, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F x) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F p := by
  set e := chartAt ℂ p with he
  set e' := chartAt ℂ (F p) with he'
  set Φ : ℂ → ℂ := e' ∘ F ∘ e.symm with hΦ
  have hN : ∀ᶠ x in 𝓝 p, x ∈ e.source ∧ F x ∈ e'.source ∧
      (x ≠ p → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F x) := by
    refine Filter.Eventually.and (show ∀ᶠ x in 𝓝 p, x ∈ e.source from
      e.open_source.mem_nhds (mem_chart_source ℂ p)) (Filter.Eventually.and
      (show ∀ᶠ x in 𝓝 p, F x ∈ e'.source from
        hc.preimage_mem_nhds (e'.open_source.mem_nhds (mem_chart_source ℂ (F p)))) ?_)
    exact eventually_nhdsWithin_iff.1 hd |>.mono fun x hx h => hx h
  obtain ⟨N, hNp, hNprop⟩ := hN.exists_mem
  have hep : e.symm (e p) = p := e.left_inv (mem_chart_source ℂ p)
  set Nz := e.target ∩ e.symm ⁻¹' N with hNz
  have hNz : Nz ∈ 𝓝 (e p) := by
    refine inter_mem (e.open_target.mem_nhds (e.map_source (mem_chart_source ℂ p))) ?_
    exact (e.continuousAt_symm (e.map_source (mem_chart_source ℂ p))).preimage_mem_nhds
      (by rw [hep]; exact hNp)
  have hdiff : DifferentiableOn ℂ Φ (Nz \ {e p}) := by
    rintro z ⟨⟨hzt, hzN⟩, hzp⟩
    have hxp : e.symm z ≠ p := fun h => hzp (by rw [mem_singleton_iff, ← h, e.right_inv hzt])
    obtain ⟨hxs, hFx, hmd⟩ := hNprop _ hzN
    have := ((mdifferentiableAt_iff_chart hxs hFx).1 (hmd hxp)).2
    rw [e.right_inv hzt] at this
    exact this.differentiableWithinAt
  have hcont : ContinuousAt Φ (e p) := by
    have h1 : ContinuousAt (F ∘ e.symm) (e p) :=
      ContinuousAt.comp_of_eq hc (e.continuousAt_symm (e.map_source (mem_chart_source ℂ p))) hep
    exact ContinuousAt.comp_of_eq (e'.continuousAt (mem_chart_source ℂ (F p))) h1
      (by simp only [Function.comp_apply, hep])
  have hD := (Complex.differentiableOn_compl_singleton_and_continuousAt_iff hNz).1 ⟨hdiff, hcont⟩
  exact (mdifferentiableAt_iff_chart (mem_chart_source ℂ p) (mem_chart_source ℂ (F p))).2
    ⟨hc, hD.differentiableAt hNz⟩

end Removable

/-- Conformality almost everywhere is monotone in the set. -/
theorem IsConformalAEOn.mono {X : Type*} {Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] {f : X → Y} {E E' : Set X}
    (h : IsConformalAEOn f E) (hE : E' ⊆ E) : IsConformalAEOn f E' := fun x => by
  obtain ⟨hΩ, D, hD, hae⟩ := h x
  exact ⟨hΩ, D, hD, ae_restrict_of_ae_restrict_of_subset
    (inter_subset_inter_right _ (preimage_mono hE)) hae⟩

/-- **The constructed pullback.** For a `Kφ`-quasiconformal marking, the Beltrami surface of
`φ ∘ f` on `W_reg` is a marked pullback. -/
theorem isMarkedPullback_pbData {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ) ω S] {A : Set S} (hA : IsClosed A) (f : LocalMap S)
    (hf : Continuous f.map) {K : ℝ}
    (hfqc : IsLocallyKQCOn K f.totalize (regDomain f A))
    (hdisc : ∀ x ∈ (f.source : Set S), f.totalize x ∈ A →
      ∀ᶠ y in 𝓝[≠] x, y ∈ regDomain f A)
    (m : MarkedStructure S) {Kφ : ℝ} (hφ : IsKQuasiconformal Kφ m.marking)
    (hK' : 1 ≤ K * Kφ) :
    IsMarkedPullback f m (pbData hK' (isOpen_regDomain hf hA)
      (m.marking.continuous.comp_continuousOn
        ((f.continuousOn_totalize hf).mono inter_subset_left)) (hfqc.comp hφ)).toMarkedStructure := by
  have hV : IsOpen (regDomain f A) := isOpen_regDomain hf hA
  have htot : ContinuousOn f.totalize (f.source : Set S) := f.continuousOn_totalize hf
  have hG : ContinuousOn (m.marking ∘ f.totalize) (regDomain f A) :=
    m.marking.continuous.comp_continuousOn (htot.mono inter_subset_left)
  have hloc : IsLocallyKQCOn (K * Kφ) (m.marking ∘ f.totalize) (regDomain f A) :=
    hfqc.comp hφ
  set d := pbData hK' hV hG hloc with hd
  refine ⟨?_, ?_⟩
  · -- holomorphy on `ψ(W)`
    have hreg : ∀ y ∈ regDomain f A, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
        ((m.marking ∘ f.totalize) ∘ (BeltramiSurface.toSurface d).symm)
        (BeltramiSurface.toSurface d y) := fun y hy => mdifferentiableAt_pbData hK' hV hG hloc hy
    rintro _ ⟨x, hx, rfl⟩
    refine MDifferentiableAt.mdifferentiableWithinAt ?_
    show MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
      ((m.marking ∘ f.totalize) ∘ (BeltramiSurface.toSurface d).symm)
      (BeltramiSurface.toSurface d x)
    by_cases hxA : f.totalize x ∈ A
    · refine mdifferentiableAt_of_punctured ?_ ?_
      · exact (m.marking.continuous.continuousAt.comp
          (htot.continuousAt (f.source.isOpen.mem_nhds hx))).comp
          (BeltramiSurface.toSurface d).symm.continuous.continuousAt
      · exact (hdisc x hx hxA).mono fun y hy => hreg y hy
    · exact hreg x ⟨hx, hxA⟩
  · -- conformality off `W`
    exact (isConformalAEOn_toSurface_pbData hK' hV hG hloc).mono
      (compl_subset_compl.2 inter_subset_left)

/-- **Existence of the marked pullback** (§2). Let `f` be continuous and locally
`K`-quasiconformal on `W_reg = W ∖ f⁻¹(A)`, and let every point of `W ∩ f⁻¹(A)` have a punctured
neighbourhood inside `W_reg`. Then every marked structure has a marked pullback under `f`. -/
theorem exists_isMarkedPullback {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ) ω S] {A : Set S} (hA : IsClosed A) (f : LocalMap S)
    (hf : Continuous f.map) {K : ℝ} (hK : 1 ≤ K)
    (hfqc : IsLocallyKQCOn K f.totalize (regDomain f A))
    (hdisc : ∀ x ∈ (f.source : Set S), f.totalize x ∈ A →
      ∀ᶠ y in 𝓝[≠] x, y ∈ regDomain f A)
    (m : MarkedStructure S) : ∃ m' : MarkedStructure S, IsMarkedPullback f m m' := by
  obtain ⟨Kφ, hφ⟩ := m.isQuasiconformal
  exact ⟨_, isMarkedPullback_pbData hA f hf hfqc hdisc m hφ
    (one_le_mul_of_one_le_of_one_le hK hφ.1)⟩

end Thurston

end
