module

public import Thurston.Teichmuller.QCCalculus
public import LiZhongQC.Ch01.S07_GeometricDefinition

@[expose] public section

/-! # Quasiconformality of positive (C^1) homeomorphisms on compact surfaces -/

open Set Function Filter Topology LiZhongQC
open scoped ContDiff Manifold
noncomputable section
namespace Thurston

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y]

private theorem isKQC_near_in_other_charts [IsManifold 𝓘(ℂ) 1 X] [IsManifold 𝓘(ℂ) 1 Y]
    {f : X ≃ₜ Y} {K : ℝ} {e : OpenPartialHomeomorph X ℂ} {e' : OpenPartialHomeomorph Y ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X) (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 Y)
    {y : X} {V : Set ℂ} (hV : IsOpen V) (hsub : V ⊆ localDomain f y)
    (hQC : IsKQC (localExpr f y) V K)
    {z : ℂ} (hz : z ∈ chartDomain e e' f) (hyp : e.symm z ∈ (chartAt ℂ y).symm '' V) :
    ∃ D : Set ℂ, IsOpen D ∧ z ∈ D ∧ D ⊆ chartDomain e e' f ∧ IsKQC (chartExpr e e' f) D K := by
  let c := chartAt ℂ y
  let c' := chartAt ℂ (f y)
  let T := chartExpr e c id
  let W := (chartDomain e e' f ∩ chartDomain e c id) ∩ chartDomain e c' f
  let D := W ∩ T ⁻¹' V
  have hWo : IsOpen W := ((isOpen_chartDomain f.continuous e e').inter
    (isOpen_chartDomain continuous_id e c)).inter (isOpen_chartDomain f.continuous e c')
  have hc : ContinuousOn T W := (isHomeomorphOnto_chartExpr (Homeomorph.refl X) e c).1.mono
    (fun _ h => h.1.2)
  have hDo : IsOpen D := hc.isOpen_inter_preimage hWo hV
  obtain ⟨v, hv, hvz⟩ := hyp
  have hvDom := hsub hv
  have hSource : e.symm z ∈ c.source := hvz ▸ c.map_target hvDom.1
  have hTarget : f (e.symm z) ∈ c'.source := by
    rw [← hvz]
    exact hvDom.2
  have hzD : z ∈ D := by
    refine ⟨⟨⟨hz, hz.1, hSource⟩, hz.1, hTarget⟩, ?_⟩
    change c (e.symm z) ∈ V
    rw [← hvz, c.right_inv hvDom.1]
    exact hv
  have hT : IsKQC T D 1 :=
    nx_isKQC_restrict (isKQC_one_transition he (IsManifold.chart_mem_maximalAtlas y)) hDo
      fun _ w => w.1.1.2
  have hTD : T '' D ⊆ V := by
    rintro _ ⟨w, hw, rfl⟩
    exact hw.2
  have hLoc := nx_isKQC_restrict hQC (isOpen_image_of_isKQC hT) hTD
  have h12 := thm7_1_comp hT hLoc subset_rfl
  have hT' : IsKQC (chartExpr c' e' id) (chartDomain c' e' id) 1 :=
    isKQC_one_transition (IsManifold.chart_mem_maximalAtlas (f y)) he'
  have hImg : (localExpr f y ∘ T) '' D ⊆ chartDomain c' e' id := by
    rintro _ ⟨w, hw, rfl⟩
    have hwc : e.symm w ∈ c.source := hw.1.1.2.2
    have hwf : f (e.symm w) ∈ c'.source := hw.1.2.2
    show c' (f (c.symm (c (e.symm w)))) ∈ c'.target ∧
      c'.symm (c' (f (c.symm (c (e.symm w))))) ∈ e'.source
    rw [c.left_inv hwc, c'.left_inv hwf]
    exact ⟨c'.map_source hwf, hw.1.1.1.2⟩
  have h123 := thm7_1_comp h12 hT' hImg
  rw [one_mul, mul_one] at h123
  refine ⟨D, hDo, hzD, fun _ hw => hw.1.1.1, ad_isKQC_congr h123 fun w hw => ?_⟩
  have hwc : e.symm w ∈ c.source := hw.1.1.2.2
  have hwf : f (e.symm w) ∈ c'.source := hw.1.2.2
  show e' (f (e.symm w)) = e' (c'.symm (c' (f (c.symm (c (e.symm w))))))
  rw [c.left_inv hwc, c'.left_inv hwf]

/-- A homeomorphism of a compact Riemann surface is quasiconformal if it has
a finite quasiconformal bound near each point in its preferred charts. -/
theorem isQuasiconformal_of_compact_locally_quasiconformal
    [CompactSpace X] [IsManifold 𝓘(ℂ) 1 X] [IsManifold 𝓘(ℂ) 1 Y] (f : X ≃ₜ Y)
    (hLocal : ∀ x : X, ∃ (V : Set ℂ) (K : ℝ),
      IsOpen V ∧ chartAt ℂ x x ∈ V ∧ V ⊆ localDomain f x ∧ IsKQC (localExpr f x) V K) :
    IsQuasiconformal f := by
  classical
  choose V K hV hxV hsub hQC using hLocal
  let U (x : X) := (chartAt ℂ x).symm '' V x
  have hU (x : X) : IsOpen (U x) :=
    (chartAt ℂ x).symm.isOpen_image_of_subset_source (hV x) ((hsub x).trans inter_subset_left)
  have hxU (x : X) : x ∈ U x :=
    ⟨chartAt ℂ x x, hxV x, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)⟩
  obtain ⟨N, hN⟩ := isCompact_univ.elim_finite_subcover U hU
    (fun x _ => mem_iUnion.2 ⟨x, hxU x⟩)
  obtain ⟨M, hM⟩ := (N.finite_toSet.image K).bddAbove
  have hBound (y : X) (hy : y ∈ N) : K y ≤ max 1 M :=
    (hM (mem_image_of_mem K hy)).trans (le_max_right _ _)
  refine ⟨max 1 M, le_max_left _ _, fun x => ?_⟩
  let e := chartAt ℂ x
  let e' := chartAt ℂ (f x)
  apply isKQC_chartExpr_of_local (le_max_left _ _) f e e'
  intro z hz
  obtain ⟨y, hy, hzU⟩ := mem_iUnion₂.1 (hN (mem_univ (e.symm z)))
  exact isKQC_near_in_other_charts (IsManifold.chart_mem_maximalAtlas x)
    (IsManifold.chart_mem_maximalAtlas (f x)) (hV y) (hsub y)
    ((hQC y).mono (hBound y hy)) hz hzU

/-- Positive (C^1) chart expressions on a compact Riemann surface have
uniform quasiconformal distortion. The pointwise condition is positivity
of the real Jacobian at the chart centre. -/
theorem isQuasiconformal_of_compact_contDiff_localExpr
    [CompactSpace X] [IsManifold 𝓘(ℂ) 1 X] [IsManifold 𝓘(ℂ) 1 Y] (f : X ≃ₜ Y)
    (hSmooth : ∀ x : X, ContDiffOn ℝ 1 (localExpr f x) (localDomain f x))
    (hPositive : ∀ x : X, 0 < jacobian (localExpr f x) (chartAt ℂ x x)) :
    IsQuasiconformal f := by
  apply isQuasiconformal_of_compact_locally_quasiconformal f
  intro x
  let z := chartAt ℂ x x
  let g := localExpr f x
  let D := localDomain f x
  have hD : IsOpen D := isOpen_localDomain f.continuous x
  have hz : z ∈ D := by
    refine ⟨(chartAt ℂ x).map_source (mem_chart_source ℂ x), ?_⟩
    change f ((chartAt ℂ x).symm (chartAt ℂ x x)) ∈ (chartAt ℂ (f x)).source
    rw [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)]
    exact mem_chart_source ℂ (f x)
  have hC : ContDiffOn ℝ 1 g D := hSmooth x
  obtain ⟨hDz, hDzbar⟩ := continuousOn_dz_dzbar hC hD
  have hJ : 0 < ‖dz g z‖ ^ 2 - ‖dzbar g z‖ ^ 2 := hPositive x
  have hLt : ‖dzbar g z‖ < ‖dz g z‖ := by
    by_contra! hn
    nlinarith [norm_nonneg (dz g z), norm_nonneg (dzbar g z)]
  let U := D ∩ (fun w => ‖dz g w‖) ⁻¹' Ioi (0 : ℝ)
  have hU : IsOpen U := hDz.norm.isOpen_inter_preimage hD isOpen_Ioi
  have hzU : z ∈ U := ⟨hz, (norm_nonneg _).trans_lt hLt⟩
  have hDzNe (w : ℂ) (hw : w ∈ U) : dz g w ≠ 0 := norm_pos_iff.mp hw.2
  have hMu : ContinuousOn (complexDilatation g) U :=
    (hDzbar.mono inter_subset_left).div (hDz.mono inter_subset_left) hDzNe
  have hMuLt : ‖complexDilatation g z‖ < 1 := by
    rw [complexDilatation, norm_div, div_lt_iff₀ hzU.2, one_mul]
    exact hLt
  let E := U ∩ (fun w => ‖complexDilatation g w‖) ⁻¹' Iio (1 : ℝ)
  have hE : IsOpen E := hMu.norm.isOpen_inter_preimage hU isOpen_Iio
  have hzE : z ∈ E := ⟨hzU, hMuLt⟩
  have hQ : ContinuousOn (dilatationQuotient g) E := by
    have hNorm : ContinuousOn (fun w => ‖complexDilatation g w‖) E :=
      hMu.norm.mono inter_subset_left
    exact (continuousOn_const.add hNorm).div (continuousOn_const.sub hNorm)
      (fun w hw => (sub_pos.2 hw.2).ne')
  let K := max 1 (dilatationQuotient g z + 1)
  let V := E ∩ dilatationQuotient g ⁻¹' Iio K
  have hV : IsOpen V := hQ.isOpen_inter_preimage hE isOpen_Iio
  have hzV : z ∈ V := ⟨hzE, (lt_add_one _).trans_le (le_max_right _ _)⟩
  have hsub : V ⊆ D := inter_subset_left.trans (inter_subset_left.trans inter_subset_left)
  have hHomeo := isHomeomorphOnto_chartExpr f (chartAt ℂ x) (chartAt ℂ (f x))
  refine ⟨V, K, hV, hzV, hsub, isKQC_of_isC1Quasiconformal
    ⟨hV, le_max_left _ _, hC.mono hsub, ?_, ?_⟩⟩
  · exact qcl_f_isHomeomorphOnto_of_injOn hV (hHomeo.1.mono hsub) (hHomeo.2.1.mono hsub)
  · intro w hw
    have hlt : ‖complexDilatation g w‖ < 1 := hw.1.2
    rw [complexDilatation, norm_div, div_lt_iff₀ hw.1.1.2, one_mul] at hlt
    exact ⟨hlt, le_of_lt hw.2⟩

end Thurston
