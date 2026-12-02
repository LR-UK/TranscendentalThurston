module

public import Thurston.Teichmuller.QC
public import Thurston.Teichmuller.Isotopy
public import LiZhongQC.Ch02.S13_Representation
public import LiZhongQC.Lemmas.Conformal
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas

@[expose] public section

/-! # Calculus of quasiconformal homeomorphisms of Riemann surfaces

`IsKQuasiconformal K f` asks that the local expressions of `f` in the preferred charts be
`K`-quasiconformal (Li–Zhong's geometric definition). On spaces with holomorphic chart transitions
(`IsManifold 𝓘(ℂ) 1`) this does not depend on the charts:

* **Chart independence** (`isKQC_chartExpr`, `isKQuasiconformal_iff_chartExpr`,
  `isKQuasiconformal_iff_chartAt`). For charts `e`, `e'` of the maximal atlases, the expression
  `e' ∘ f ∘ e⁻¹` is `K`-q.c. on its natural domain. Near a point it factors as
  `T' ∘ (local expression) ∘ T` with conformal chart transitions `T`, `T'`; Li–Zhong's
  removability theorem (`s13x_removable`, empty exceptional set) glues the local statements.
* **Composition** (`IsKQuasiconformal.trans`, Li–Zhong Theorem 7.1) and **inverse**
  (`IsKQuasiconformal.symm`, Li–Zhong Theorem 7.2).
* **Biholomorphisms are `1`-q.c.** (`isKQuasiconformal_one_of_diffeomorph`), so composing with a
  biholomorphism keeps `K`.
* **Conjugation of isotopies** (`IsotopicToIdRel.conj`).
-/

open Set Filter Topology LiZhongQC TauCeti unitInterval
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

section Charts

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y]
  [ChartedSpace ℂ Y]

/-- The expression `e' ∘ f ∘ e⁻¹` of `f` in arbitrary charts `e`, `e'`. -/
def chartExpr (e : OpenPartialHomeomorph X ℂ) (e' : OpenPartialHomeomorph Y ℂ) (f : X → Y) :
    ℂ → ℂ :=
  e' ∘ f ∘ e.symm

/-- The natural domain of `chartExpr e e' f`. -/
def chartDomain (e : OpenPartialHomeomorph X ℂ) (e' : OpenPartialHomeomorph Y ℂ) (f : X → Y) :
    Set ℂ :=
  e.target ∩ e.symm ⁻¹' (f ⁻¹' e'.source)

theorem localExpr_eq_chartExpr (f : X → Y) (x : X) :
    localExpr f x = chartExpr (chartAt ℂ x) (chartAt ℂ (f x)) f := rfl

theorem localDomain_eq_chartDomain (f : X → Y) (x : X) :
    localDomain f x = chartDomain (chartAt ℂ x) (chartAt ℂ (f x)) f := rfl

omit [ChartedSpace ℂ X] [ChartedSpace ℂ Y] in
theorem isOpen_chartDomain {f : X → Y} (hf : Continuous f) (e : OpenPartialHomeomorph X ℂ)
    (e' : OpenPartialHomeomorph Y ℂ) : IsOpen (chartDomain e e' f) :=
  e.isOpen_inter_preimage_symm (e'.open_source.preimage hf)

omit [ChartedSpace ℂ X] [ChartedSpace ℂ Y] in
/-- Chart expressions of a homeomorphism are homeomorphisms onto their images. -/
theorem isHomeomorphOnto_chartExpr (f : X ≃ₜ Y) (e : OpenPartialHomeomorph X ℂ)
    (e' : OpenPartialHomeomorph Y ℂ) :
    IsHomeomorphOnto (chartExpr e e' f) (chartDomain e e' f)
      (chartExpr e e' f '' chartDomain e e' f) := by
  let P := e.symm.trans (f.toOpenPartialHomeomorph.trans e')
  have hP : (P : ℂ → ℂ) = chartExpr e e' f := rfl
  have hs : P.source = chartDomain e e' f := by
    simp [P, chartDomain]
  rw [← hP, ← hs]
  refine ⟨P.continuousOn, P.injOn, rfl, ?_⟩
  refine (P.continuousOn_symm.mono ?_).congr ?_
  · rintro _ ⟨w, hw, rfl⟩
    exact P.map_source hw
  · rintro _ ⟨w, hw, rfl⟩
    rw [P.injOn.leftInvOn_invFunOn hw, P.left_inv hw]

omit [ChartedSpace ℂ X] [ChartedSpace ℂ Y] in
/-- **Local criterion.** A chart expression of a homeomorphism which is `K`-q.c. near every point
of its domain is `K`-q.c. (Li–Zhong's removability theorem with empty exceptional set). -/
theorem isKQC_chartExpr_of_local {K : ℝ} (hK : 1 ≤ K) (f : X ≃ₜ Y)
    (e : OpenPartialHomeomorph X ℂ) (e' : OpenPartialHomeomorph Y ℂ)
    (h : ∀ z ∈ chartDomain e e' f, ∃ V : Set ℂ, IsOpen V ∧ z ∈ V ∧ V ⊆ chartDomain e e' f ∧
      IsKQC (chartExpr e e' f) V K) :
    IsKQC (chartExpr e e' f) (chartDomain e e' f) K :=
  s13x_removable (L := ∅) (isOpen_chartDomain f.continuous e e') hK
    (isHomeomorphOnto_chartExpr f e e') MeasureTheory.measure_empty
    (Eventually.of_forall fun _ => by simp) (Eventually.of_forall fun _ => by simp)
    fun z hz => h z hz.1

omit [ChartedSpace ℂ X] [ChartedSpace ℂ Y] in
/-- The inverse of a `K`-q.c. chart expression is `K`-q.c. (Li–Zhong Theorem 7.2). -/
theorem isKQC_chartExpr_symm {K : ℝ} {f : X ≃ₜ Y} {e : OpenPartialHomeomorph X ℂ}
    {e' : OpenPartialHomeomorph Y ℂ} (h : IsKQC (chartExpr e e' f) (chartDomain e e' f) K) :
    IsKQC (chartExpr e' e f.symm) (chartDomain e' e f.symm) K := by
  have hback : ∀ w ∈ chartDomain e' e f.symm, chartExpr e' e f.symm w ∈ chartDomain e e' f ∧
      chartExpr e e' f (chartExpr e' e f.symm w) = w := by
    intro w hw
    have h1 : f.symm (e'.symm w) ∈ e.source := hw.2
    refine ⟨⟨e.map_source h1, ?_⟩, ?_⟩
    · show f (e.symm (e (f.symm (e'.symm w)))) ∈ e'.source
      rw [e.left_inv h1, f.apply_symm_apply]
      exact e'.map_target hw.1
    · show e' (f (e.symm (e (f.symm (e'.symm w))))) = w
      rw [e.left_inv h1, f.apply_symm_apply, e'.right_inv hw.1]
  have himg : chartExpr e e' f '' chartDomain e e' f = chartDomain e' e f.symm := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hfz : f (e.symm z) ∈ e'.source := hz.2
      refine ⟨e'.map_source hfz, ?_⟩
      show f.symm (e'.symm (e' (f (e.symm z)))) ∈ e.source
      rw [e'.left_inv hfz, f.symm_apply_apply]
      exact e.map_target hz.1
    · intro hw
      exact ⟨_, (hback w hw).1, (hback w hw).2⟩
  have hinv := thm7_2_inv h
  rw [himg] at hinv
  have hinj : InjOn (chartExpr e e' f) (chartDomain e e' f) := h.2.2.1.2.1
  refine ad_isKQC_congr hinv fun w hw => ?_
  calc chartExpr e' e f.symm w
      = Function.invFunOn (chartExpr e e' f) (chartDomain e e' f)
          (chartExpr e e' f (chartExpr e' e f.symm w)) :=
        (hinj.leftInvOn_invFunOn (hback w hw).1).symm
    _ = Function.invFunOn (chartExpr e e' f) (chartDomain e e' f) w := by
        rw [(hback w hw).2]

variable [IsManifold 𝓘(ℂ) 1 X] [IsManifold 𝓘(ℂ) 1 Y]

omit [IsManifold 𝓘(ℂ) 1 X] [IsManifold 𝓘(ℂ) 1 Y] in
/-- A holomorphic map, injective on `S`, is conformal in charts of the maximal atlases on the chart
image of `S`. -/
theorem isConformalOnto_chartExpr {φ : X → Y} {S : Set X}
    (hφ : ∀ x ∈ S, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ x) (hinj : InjOn φ S)
    {e : OpenPartialHomeomorph X ℂ} {e' : OpenPartialHomeomorph Y ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X) (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 Y) :
    IsConformalOnto (chartExpr e e' φ) (chartDomain e e' φ ∩ e.symm ⁻¹' S)
      (chartExpr e e' φ '' (chartDomain e e' φ ∩ e.symm ⁻¹' S)) := by
  refine ⟨fun z hz => ?_, fun z hz w hw hzw => ?_, rfl⟩
  · have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (chartExpr e e' φ) z :=
      (((contMDiffAt_of_mem_maximalAtlas he' hz.1.2).mdifferentiableAt one_ne_zero).comp _
        (hφ _ hz.2)).comp z
        ((contMDiffAt_symm_of_mem_maximalAtlas he hz.1.1).mdifferentiableAt one_ne_zero)
    rw [mdifferentiableAt_iff_differentiableAt] at h1
    exact h1.differentiableWithinAt
  · have h1 := e'.injOn hz.1.2 hw.1.2 hzw
    have h2 := hinj hz.2 hw.2 h1
    rw [← e.right_inv hz.1.1, h2, e.right_inv hw.1.1]

omit [IsManifold 𝓘(ℂ) 1 X] [IsManifold 𝓘(ℂ) 1 Y] in
/-- Chart transitions of the maximal atlas are conformal. -/
theorem isConformalOnto_transition {e e' : OpenPartialHomeomorph X ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X) (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X) :
    IsConformalOnto (chartExpr e e' id) (chartDomain e e' id)
      (chartExpr e e' id '' chartDomain e e' id) := by
  have h := isConformalOnto_chartExpr (φ := (id : X → X)) (S := univ)
    (fun _ _ => mdifferentiableAt_id) (injOn_id _) he he'
  simpa only [preimage_univ, inter_univ] using h

omit [IsManifold 𝓘(ℂ) 1 X] [IsManifold 𝓘(ℂ) 1 Y] in
/-- Chart transitions of the maximal atlas are `1`-q.c. on their domains. -/
theorem isKQC_one_transition {e e' : OpenPartialHomeomorph X ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X) (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X) :
    IsKQC (chartExpr e e' id) (chartDomain e e' id) 1 :=
  isKQC_one_of_conformal (isOpen_chartDomain continuous_id e e') (isConformalOnto_transition he he')

/-- **Chart independence.** A `K`-quasiconformal homeomorphism is `K`-q.c. in any pair of charts
of the maximal atlases. -/
theorem isKQC_chartExpr {K : ℝ} {f : X ≃ₜ Y} (hf : IsKQuasiconformal K f)
    {e : OpenPartialHomeomorph X ℂ} {e' : OpenPartialHomeomorph Y ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X) (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 Y) :
    IsKQC (chartExpr e e' f) (chartDomain e e' f) K := by
  refine isKQC_chartExpr_of_local hf.1 f e e' fun z hz => ?_
  set y := e.symm z
  set c := chartAt ℂ y
  set c' := chartAt ℂ (f y)
  set D := (chartDomain e e' f ∩ chartDomain e c id) ∩ chartDomain e c' f
  have hDo : IsOpen D := ((isOpen_chartDomain f.continuous e e').inter
    (isOpen_chartDomain continuous_id e c)).inter (isOpen_chartDomain f.continuous e c')
  have hzD : z ∈ D := ⟨⟨hz, hz.1, mem_chart_source ℂ y⟩, hz.1, mem_chart_source ℂ (f y)⟩
  -- the transition `T = c ∘ e⁻¹`
  have hT1 : IsKQC (chartExpr e c id) D 1 :=
    nx_isKQC_restrict (isKQC_one_transition he (IsManifold.chart_mem_maximalAtlas y)) hDo
      fun w hw => hw.1.2
  have hsub1 : chartExpr e c id '' D ⊆ localDomain f y := by
    rintro _ ⟨w, hw, rfl⟩
    have hwc : e.symm w ∈ c.source := hw.1.2.2
    refine ⟨c.map_source hwc, ?_⟩
    show f (c.symm (c (e.symm w))) ∈ c'.source
    rw [c.left_inv hwc]
    exact hw.2.2
  have hL : IsKQC (localExpr f y) (chartExpr e c id '' D) K :=
    nx_isKQC_restrict (hf.2 y) (isOpen_image_of_isKQC hT1) hsub1
  have h12 := thm7_1_comp hT1 hL subset_rfl
  -- the transition `T' = e' ∘ c'⁻¹`
  have hT'1 : IsKQC (chartExpr c' e' id) (chartDomain c' e' id) 1 :=
    isKQC_one_transition (IsManifold.chart_mem_maximalAtlas (f y)) he'
  have hsub2 : (localExpr f y ∘ chartExpr e c id) '' D ⊆ chartDomain c' e' id := by
    rintro _ ⟨w, hw, rfl⟩
    have hwc : e.symm w ∈ c.source := hw.1.2.2
    have hfw : f (e.symm w) ∈ c'.source := hw.2.2
    show c' (f (c.symm (c (e.symm w)))) ∈ c'.target ∧
      c'.symm (c' (f (c.symm (c (e.symm w))))) ∈ e'.source
    rw [c.left_inv hwc, c'.left_inv hfw]
    exact ⟨c'.map_source hfw, hw.1.1.2⟩
  have h123 := thm7_1_comp h12 hT'1 hsub2
  rw [one_mul, mul_one] at h123
  refine ⟨D, hDo, hzD, fun w hw => hw.1.1, ad_isKQC_congr h123 fun w hw => ?_⟩
  have hwc : e.symm w ∈ c.source := hw.1.2.2
  have hfw : f (e.symm w) ∈ c'.source := hw.2.2
  show e' (f (e.symm w)) = e' (c'.symm (c' (f (c.symm (c (e.symm w))))))
  rw [c.left_inv hwc, c'.left_inv hfw]

/-- **Chart independence**: `K`-quasiconformality in the preferred charts is equivalent to
`K`-quasiconformality in all pairs of charts of the maximal atlases. -/
theorem isKQuasiconformal_iff_chartExpr {K : ℝ} {f : X ≃ₜ Y} :
    IsKQuasiconformal K f ↔ 1 ≤ K ∧ ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X,
      ∀ e' ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 Y, IsKQC (chartExpr e e' f) (chartDomain e e' f) K :=
  ⟨fun hf => ⟨hf.1, fun _ he _ he' => isKQC_chartExpr hf he he'⟩, fun h =>
    ⟨h.1, fun x => h.2 _ (IsManifold.chart_mem_maximalAtlas x) _
      (IsManifold.chart_mem_maximalAtlas (f x))⟩⟩

/-- **Chart independence** for the preferred charts: `f` is `K`-q.c. iff every two-chart
expression `φ_b ∘ f ∘ φ_a⁻¹` is `K`-q.c. on its natural domain. -/
theorem isKQuasiconformal_iff_chartAt {K : ℝ} {f : X ≃ₜ Y} :
    IsKQuasiconformal K f ↔ 1 ≤ K ∧ ∀ (a : X) (b : Y),
      IsKQC (chartExpr (chartAt ℂ a) (chartAt ℂ b) f) (chartDomain (chartAt ℂ a) (chartAt ℂ b) f)
        K :=
  ⟨fun hf => ⟨hf.1, fun a b => isKQC_chartExpr hf (IsManifold.chart_mem_maximalAtlas a)
    (IsManifold.chart_mem_maximalAtlas b)⟩, fun h => ⟨h.1, fun x => h.2 x (f x)⟩⟩

variable {Z : Type*} [TopologicalSpace Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) 1 Z]

/-- Composition in charts of the maximal atlases. -/
theorem isKQC_chartExpr_trans {K₁ K₂ : ℝ} {f : X ≃ₜ Y} {g : Y ≃ₜ Z}
    (hf : IsKQuasiconformal K₁ f) (hg : IsKQuasiconformal K₂ g)
    {e : OpenPartialHomeomorph X ℂ} {e'' : OpenPartialHomeomorph Z ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X)
    (he'' : e'' ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 Z) :
    IsKQC (chartExpr e e'' (f.trans g)) (chartDomain e e'' (f.trans g)) (K₁ * K₂) := by
  refine isKQC_chartExpr_of_local (one_le_mul_of_one_le_of_one_le hf.1 hg.1) (f.trans g) e e''
    fun z hz => ?_
  set y := e.symm z
  set c := chartAt ℂ (f y)
  set D := chartDomain e e'' (f.trans g) ∩ chartDomain e c f
  have hDo : IsOpen D := (isOpen_chartDomain (f.trans g).continuous e e'').inter
    (isOpen_chartDomain f.continuous e c)
  have hzD : z ∈ D := ⟨hz, hz.1, mem_chart_source ℂ (f y)⟩
  have h1 := nx_isKQC_restrict (isKQC_chartExpr hf he (IsManifold.chart_mem_maximalAtlas (f y)))
    hDo inter_subset_right
  have hsub : chartExpr e c f '' D ⊆ chartDomain c e'' g := by
    rintro _ ⟨w, hw, rfl⟩
    have hfw : f (e.symm w) ∈ c.source := hw.2.2
    refine ⟨c.map_source hfw, ?_⟩
    show g (c.symm (c (f (e.symm w)))) ∈ e''.source
    rw [c.left_inv hfw]
    exact hw.1.2
  have h12 := thm7_1_comp h1
    (isKQC_chartExpr hg (IsManifold.chart_mem_maximalAtlas (f y)) he'') hsub
  refine ⟨D, hDo, hzD, inter_subset_left, ad_isKQC_congr h12 fun w hw => ?_⟩
  have hfw : f (e.symm w) ∈ c.source := hw.2.2
  show e'' (g (f (e.symm w))) = e'' (g (c.symm (c (f (e.symm w)))))
  rw [c.left_inv hfw]

/-- **Composition** of quasiconformal homeomorphisms (Li–Zhong Theorem 7.1). -/
theorem IsKQuasiconformal.trans {K₁ K₂ : ℝ} {f : X ≃ₜ Y} {g : Y ≃ₜ Z}
    (hf : IsKQuasiconformal K₁ f) (hg : IsKQuasiconformal K₂ g) :
    IsKQuasiconformal (K₁ * K₂) (f.trans g) :=
  ⟨one_le_mul_of_one_le_of_one_le hf.1 hg.1, fun x =>
    isKQC_chartExpr_trans hf hg (IsManifold.chart_mem_maximalAtlas x)
      (IsManifold.chart_mem_maximalAtlas _)⟩

/-- **Inverse** of a quasiconformal homeomorphism (Li–Zhong Theorem 7.2). -/
theorem IsKQuasiconformal.symm {K : ℝ} {f : X ≃ₜ Y} (hf : IsKQuasiconformal K f) :
    IsKQuasiconformal K f.symm :=
  ⟨hf.1, fun x => isKQC_chartExpr_symm (e := chartAt ℂ (f.symm x)) (e' := chartAt ℂ x)
    (isKQC_chartExpr hf (IsManifold.chart_mem_maximalAtlas _)
      (IsManifold.chart_mem_maximalAtlas x))⟩

theorem IsQuasiconformal.trans {f : X ≃ₜ Y} {g : Y ≃ₜ Z} (hf : IsQuasiconformal f)
    (hg : IsQuasiconformal g) : IsQuasiconformal (f.trans g) :=
  let ⟨_, hf⟩ := hf
  let ⟨_, hg⟩ := hg
  ⟨_, hf.trans hg⟩

theorem IsQuasiconformal.symm {f : X ≃ₜ Y} (hf : IsQuasiconformal f) :
    IsQuasiconformal f.symm :=
  let ⟨_, hf⟩ := hf
  ⟨_, hf.symm⟩

/-- **Biholomorphisms are `1`-quasiconformal.** -/
theorem isKQuasiconformal_one_of_diffeomorph {n : WithTop ℕ∞}
    (c : X ≃ₘ^n⟮𝓘(ℂ), 𝓘(ℂ)⟯ Y) (hn : n ≠ 0) : IsKQuasiconformal 1 c.toHomeomorph := by
  refine ⟨le_rfl, fun x => ?_⟩
  have h := isConformalOnto_chartExpr (φ := c) (S := univ) (fun y _ => c.mdifferentiable hn y)
    c.injective.injOn (IsManifold.chart_mem_maximalAtlas x)
    (IsManifold.chart_mem_maximalAtlas (c x))
  simp only [preimage_univ, inter_univ] at h
  exact isKQC_one_of_conformal (isOpen_chartDomain c.continuous _ _) h

/-- **Biholomorphisms are `1`-quasiconformal** (`ω` version). -/
theorem isKQuasiconformal_one_of_biholomorph (c : X ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Y) :
    IsKQuasiconformal 1 c.toHomeomorph :=
  isKQuasiconformal_one_of_diffeomorph c (by simp)

/-- Post-composing with a biholomorphism keeps `K`. -/
theorem IsKQuasiconformal.trans_diffeomorph {K : ℝ} {n : WithTop ℕ∞} {f : X ≃ₜ Y}
    (hf : IsKQuasiconformal K f) (c : Y ≃ₘ^n⟮𝓘(ℂ), 𝓘(ℂ)⟯ Z) (hn : n ≠ 0) :
    IsKQuasiconformal K (f.trans c.toHomeomorph) := by
  simpa only [mul_one] using hf.trans (isKQuasiconformal_one_of_diffeomorph c hn)

/-- Pre-composing with a biholomorphism keeps `K`. -/
theorem IsKQuasiconformal.diffeomorph_trans {K : ℝ} {n : WithTop ℕ∞} {f : Y ≃ₜ Z}
    (hf : IsKQuasiconformal K f) (c : X ≃ₘ^n⟮𝓘(ℂ), 𝓘(ℂ)⟯ Y) (hn : n ≠ 0) :
    IsKQuasiconformal K (c.toHomeomorph.trans f) := by
  simpa only [one_mul] using (isKQuasiconformal_one_of_diffeomorph c hn).trans hf

end Charts

/-! ### Conjugation of isotopies -/

section Isotopy

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]

/-- The conjugate `e ∘ Φ_t ∘ e⁻¹` of an ambient isotopy `Φ` of `S` by a homeomorphism
`e : S ≃ₜ X`. -/
def conjAmbientIsotopy (e : S ≃ₜ X) (Φ : AmbientIsotopy S) : AmbientIsotopy X where
  toContinuousMap := ⟨fun p => e (Φ.toContinuousMap (p.1, e.symm p.2)), by fun_prop⟩
  isHomeomorph_total' := by
    have h := ((Homeomorph.refl I).prodCongr e).isHomeomorph.comp
      (Φ.isHomeomorph_total.comp ((Homeomorph.refl I).prodCongr e).symm.isHomeomorph)
    convert h using 1
    funext p
    simp
    rfl
  map_zero_left' y := by simp

@[simp]
theorem conjAmbientIsotopy_apply (e : S ≃ₜ X) (Φ : AmbientIsotopy S) (p : I × X) :
    (conjAmbientIsotopy e Φ).toContinuousMap p = e (Φ.toContinuousMap (p.1, e.symm p.2)) := rfl

/-- **Conjugation of isotopies**: if `H` is isotopic to the identity relative to `A`, then
`e ∘ H ∘ e⁻¹` is isotopic to the identity relative to `e '' A`. -/
theorem IsotopicToIdRel.conj {A : Set S} {H : S ≃ₜ S} (hH : IsotopicToIdRel A H) (e : S ≃ₜ X) :
    IsotopicToIdRel (e '' A) (e.symm.trans (H.trans e)) := by
  obtain ⟨Φ, hA, hΦ⟩ := hH
  refine ⟨conjAmbientIsotopy e Φ, ?_, fun x => ?_⟩
  · rintro t _ ⟨a, ha, rfl⟩
    rw [conjAmbientIsotopy_apply, e.symm_apply_apply, hA t a ha]
  · rw [AmbientIsotopy.final_apply, conjAmbientIsotopy_apply, ← AmbientIsotopy.final_apply, hΦ]
    rfl

end Isotopy

end Thurston
