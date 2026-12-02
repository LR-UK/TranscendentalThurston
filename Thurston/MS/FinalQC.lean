module

public import Thurston.MS.LiftMarkingQC
public import Thurston.Analysis.RoydenGeometric

@[expose] public section

/-! # The final slice of the lifted isotopy is quasiconformal (T5)

Let `Y`, `X` be Riemann surfaces, `U ⊆ Y` open, `g : Y → X` holomorphic and locally injective on
`U`, and `h : X ≃ₜ X` a `K`-quasiconformal homeomorphism. Let `f : Y ≃ₜ Y` be the identity off
`U` with `g ∘ f = h ∘ g` on `U`. Then `f` is `K`-quasiconformal
(`isKQuasiconformal_of_comm`).

We prove that every **two-chart expression** `φ_b ∘ f ∘ φ_a⁻¹` (`pairExpr`) is `K`-q.c. on its
natural domain (`isKQC_pairExpr`); the local expressions of `IsKQuasiconformal` are the case
`b = f a`. By Li–Zhong's removability theorem with empty exceptional set (`s13x_removable`) it
suffices to work near a point `z` of the domain. Let `y = φ_a⁻¹ z`.

* **`y ∈ U`** (`exists_isKQC_pairExpr_nhd`). Near `z`,
  `φ_b ∘ f ∘ φ_a⁻¹ = ψ⁻¹ ∘ (φ_{x'} ∘ h ∘ φ_x⁻¹) ∘ φ` with `x = g y`, `x' = h x`,
  `φ = φ_x ∘ g ∘ φ_a⁻¹` and `ψ = φ_{x'} ∘ g ∘ φ_b⁻¹` conformal (`isConformalOnto_pairExpr`):
  conformal ∘ `K`-q.c. ∘ conformal (Li–Zhong `thm7_1_comp`, `isKQC_one_of_conformal`).
* **`y ∉ U`**. Then `f y = y`. Near `z`, `φ_b ∘ f ∘ φ_a⁻¹ = T ∘ (φ_a ∘ f ∘ φ_a⁻¹)` with
  `T = φ_b ∘ φ_a⁻¹` a holomorphic chart transition. The one-chart expression `φ_a ∘ f ∘ φ_a⁻¹` is
  the identity off the chart image of `U` and `K`-q.c. on it (first case and removability), hence
  `K`-q.c. by Royden's glueing lemma (`isKQC_of_glueing`).
-/

open Set Filter Topology LiZhongQC
open scoped Manifold ContDiff

noncomputable section

namespace Thurston.MS

/-- An open partial homeomorphism of `ℂ` is a homeomorphism of every subset of its source onto its
image. -/
theorem isHomeomorphOnto_of_openPartialHomeomorph (e : OpenPartialHomeomorph ℂ ℂ) {W : Set ℂ}
    (hW : W ⊆ e.source) : IsHomeomorphOnto e W (e '' W) := by
  have hinj : InjOn e W := e.injOn.mono hW
  refine ⟨e.continuousOn.mono hW, hinj, rfl, ?_⟩
  refine (e.continuousOn_symm.mono ?_).congr ?_
  · rintro _ ⟨w, hw, rfl⟩
    exact e.map_source (hW hw)
  · rintro _ ⟨w, hw, rfl⟩
    rw [hinj.leftInvOn_invFunOn hw, e.left_inv (hW hw)]

section Charts

variable {Y X : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [TopologicalSpace X]
  [ChartedSpace ℂ X]

/-- The expression `φ_b ∘ f ∘ φ_a⁻¹` of `f` in the preferred charts at `a` and `b`. -/
def pairExpr (f : Y → X) (a : Y) (b : X) : ℂ → ℂ :=
  chartAt ℂ b ∘ f ∘ (chartAt ℂ a).symm

/-- The natural domain of `pairExpr f a b`. -/
def pairDomain (f : Y → X) (a : Y) (b : X) : Set ℂ :=
  (chartAt ℂ a).target ∩ (chartAt ℂ a).symm ⁻¹' (f ⁻¹' (chartAt ℂ b).source)

theorem localExpr_eq_pairExpr (f : Y → X) (x : Y) : localExpr f x = pairExpr f x (f x) := rfl

theorem localDomain_eq_pairDomain (f : Y → X) (x : Y) :
    localDomain f x = pairDomain f x (f x) := rfl

theorem isOpen_pairDomain_inter {f : Y → X} {S : Set Y} (hS : IsOpen S) (hf : ContinuousOn f S)
    (a : Y) (b : X) : IsOpen (pairDomain f a b ∩ (chartAt ℂ a).symm ⁻¹' S) := by
  have h := (chartAt ℂ a).isOpen_inter_preimage_symm
    (hf.isOpen_inter_preimage hS (chartAt ℂ b).open_source)
  convert h using 1
  ext z
  simp only [pairDomain, mem_inter_iff, mem_preimage]
  tauto

theorem isOpen_pairDomain {f : Y → X} (hf : Continuous f) (a : Y) (b : X) :
    IsOpen (pairDomain f a b) :=
  (chartAt ℂ a).isOpen_inter_preimage_symm ((chartAt ℂ b).open_source.preimage hf)

/-- Two-chart expressions of a homeomorphism are homeomorphisms onto their images. -/
theorem isHomeomorphOnto_pairExpr (f : Y ≃ₜ X) (a : Y) (b : X) {W : Set ℂ}
    (hW : W ⊆ pairDomain f a b) : IsHomeomorphOnto (pairExpr f a b) W (pairExpr f a b '' W) := by
  let e := (chartAt ℂ a).symm.trans (f.toOpenPartialHomeomorph.trans (chartAt ℂ b))
  have he : (e : ℂ → ℂ) = pairExpr f a b := rfl
  have hs : e.source = pairDomain f a b := by
    simp [e, pairDomain]
  rw [← he]
  exact isHomeomorphOnto_of_openPartialHomeomorph e (hs ▸ hW)

variable [IsManifold 𝓘(ℂ) 1 Y] [IsManifold 𝓘(ℂ) 1 X]

/-- A holomorphic map, injective on `S`, is conformal in charts on the chart image of `S`. -/
theorem isConformalOnto_pairExpr {φ : Y → X} {S : Set Y}
    (hφ : ∀ y ∈ S, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ y) (hinj : InjOn φ S) (a : Y) (c : X) :
    IsConformalOnto (pairExpr φ a c) (pairDomain φ a c ∩ (chartAt ℂ a).symm ⁻¹' S)
      (pairExpr φ a c '' (pairDomain φ a c ∩ (chartAt ℂ a).symm ⁻¹' S)) := by
  refine ⟨fun z hz => ?_, fun z hz w hw hzw => ?_, rfl⟩
  · have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (pairExpr φ a c) z :=
      ((mdifferentiableAt_atlas (chart_mem_atlas ℂ c) hz.1.2).comp _ (hφ _ hz.2)).comp z
        (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ a) hz.1.1)
    rw [mdifferentiableAt_iff_differentiableAt] at h1
    exact h1.differentiableWithinAt
  · have h1 := (chartAt ℂ c).injOn hz.1.2 hw.1.2 hzw
    have h2 := hinj hz.2 hw.2 h1
    rw [← (chartAt ℂ a).right_inv hz.1.1, h2, (chartAt ℂ a).right_inv hw.1.1]

omit [IsManifold 𝓘(ℂ) 1 Y] [IsManifold 𝓘(ℂ) 1 X] in
/-- Open neighbourhoods on which a map is holomorphic and injective. -/
theorem exists_open_mdiff_injOn {g : Y → X} {y : Y}
    (hg : ∀ᶠ v in 𝓝 y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g v) (hinj : ∃ N ∈ 𝓝 y, InjOn g N)
    {M : Set Y} (hM : M ∈ 𝓝 y) :
    ∃ S ⊆ M, IsOpen S ∧ y ∈ S ∧ (∀ v ∈ S, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g v) ∧ InjOn g S := by
  obtain ⟨N, hN, hNinj⟩ := hinj
  obtain ⟨S, hSsub, hSo, hyS⟩ := _root_.mem_nhds_iff.1 (inter_mem (inter_mem hg hN) hM)
  exact ⟨S, fun v hv => (hSsub hv).2, hSo, hyS, fun v hv => (hSsub hv).1.1,
    hNinj.mono fun v hv => (hSsub hv).1.2⟩

/-- **Local quasiconformality of a lift.** If `g ∘ f = h ∘ g` near `y`, with `g` holomorphic and
locally injective near `y` and near `f y`, and `h` `K`-quasiconformal, then the two-chart
expression of `f` is `K`-q.c. near the chart image of `y`. -/
theorem exists_isKQC_pairExpr_nhd {f : Y ≃ₜ Y} {g : Y → X} {h : X ≃ₜ X} {K : ℝ}
    (hK : IsKQuasiconformal K h) {y : Y}
    (hg : ∀ᶠ v in 𝓝 y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g v) (hinj : ∃ N ∈ 𝓝 y, InjOn g N)
    (hg' : ∀ᶠ v in 𝓝 (f y), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g v)
    (hinj' : ∃ N ∈ 𝓝 (f y), InjOn g N)
    (hcomm : ∀ᶠ v in 𝓝 y, g (f v) = h (g v)) {a b : Y} (ha : y ∈ (chartAt ℂ a).source)
    (hb : f y ∈ (chartAt ℂ b).source) :
    ∃ V : Set ℂ, IsOpen V ∧ chartAt ℂ a y ∈ V ∧ V ⊆ pairDomain f a b ∧
      IsKQC (pairExpr f a b) V K := by
  set x := g y
  set x' := h x
  have hgy : g (f y) = x' := hcomm.self_of_nhds
  -- the conformal factor `ψ` near `f y`
  obtain ⟨S₂, -, hS₂o, hfyS₂, hS₂d, hS₂i⟩ := exists_open_mdiff_injOn hg' hinj' univ_mem
  set V' := pairDomain g b x' ∩ (chartAt ℂ b).symm ⁻¹' S₂
  have hV'o : IsOpen V' := isOpen_pairDomain_inter hS₂o
    (fun v hv => (hS₂d v hv).continuousAt.continuousWithinAt) b x'
  have hψ := isConformalOnto_pairExpr hS₂d hS₂i b x'
  set ψ := pairExpr g b x'
  -- the conformal factor `φ` near `y`
  have hgc : ContinuousAt g y := hg.self_of_nhds.continuousAt
  have hM : g ⁻¹' (h ⁻¹' (chartAt ℂ x').source) ∈ 𝓝 y :=
    hgc.preimage_mem_nhds (h.continuous.continuousAt.preimage_mem_nhds
      ((chartAt ℂ x').open_source.mem_nhds (mem_chart_source ℂ x')))
  obtain ⟨S₁, hS₁M, hS₁o, hyS₁, hS₁d, hS₁i⟩ :=
    exists_open_mdiff_injOn hg hinj (inter_mem hM hcomm)
  set D₁ := pairDomain g a x ∩ (chartAt ℂ a).symm ⁻¹' S₁
  have hD₁o : IsOpen D₁ := isOpen_pairDomain_inter hS₁o
    (fun v hv => (hS₁d v hv).continuousAt.continuousWithinAt) a x
  have hφ₀ := isConformalOnto_pairExpr hS₁d hS₁i a x
  set φ := pairExpr g a x
  -- the neighbourhood
  have hPc : ContinuousOn (pairExpr f a b) (pairDomain f a b) :=
    (isHomeomorphOnto_pairExpr f a b subset_rfl).1
  set V := (pairDomain f a b ∩ pairExpr f a b ⁻¹' V') ∩ D₁
  have hVo : IsOpen V := (hPc.isOpen_inter_preimage (isOpen_pairDomain f.continuous a b)
    hV'o).inter hD₁o
  have hzV : chartAt ℂ a y ∈ V := by
    have hz : (chartAt ℂ a).symm (chartAt ℂ a y) = y := (chartAt ℂ a).left_inv ha
    have hzt : chartAt ℂ a y ∈ (chartAt ℂ a).target := (chartAt ℂ a).map_source ha
    refine ⟨⟨⟨hzt, by rw [mem_preimage, hz]; exact hb⟩, ?_⟩, ⟨hzt, ?_⟩, ?_⟩
    · show chartAt ℂ b (f ((chartAt ℂ a).symm (chartAt ℂ a y))) ∈ V'
      rw [hz]
      refine ⟨⟨(chartAt ℂ b).map_source hb, ?_⟩, ?_⟩ <;>
        simp only [mem_preimage, (chartAt ℂ b).left_inv hb]
      · rw [hgy]; exact mem_chart_source ℂ x'
      · exact hfyS₂
    · rw [mem_preimage, hz]; exact mem_chart_source ℂ x
    · rw [mem_preimage, hz]; exact hyS₁
  have hVD₁ : V ⊆ D₁ := inter_subset_right
  have hφ : IsConformalOnto φ V (φ '' V) :=
    ⟨hφ₀.1.mono hVD₁, hφ₀.2.1.mono hVD₁, rfl⟩
  have h1 : IsKQC φ V 1 := isKQC_one_of_conformal hVo hφ
  have hsymm : ∀ z ∈ V, (chartAt ℂ x).symm (φ z) = g ((chartAt ℂ a).symm z) := fun z hz =>
    (chartAt ℂ x).left_inv hz.2.1.2
  have hW₁ : φ '' V ⊆ localDomain (⇑h) x := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨(chartAt ℂ x).map_source hz.2.1.2, ?_⟩
    show h ((chartAt ℂ x).symm (φ z)) ∈ (chartAt ℂ x').source
    rw [hsymm z hz]
    exact (hS₁M hz.2.2).1
  have h2 : IsKQC (localExpr (⇑h) x) (φ '' V) K :=
    nx_isKQC_restrict (hK.2 x) (hφ.isOpen hVo) hW₁
  have hloc : ∀ z ∈ V, localExpr (⇑h) x (φ z) = ψ (pairExpr f a b z) := by
    intro z hz
    have hfz : f ((chartAt ℂ a).symm z) ∈ (chartAt ℂ b).source := hz.1.1.2
    show chartAt ℂ x' (h ((chartAt ℂ x).symm (φ z))) =
      chartAt ℂ x' (g ((chartAt ℂ b).symm (chartAt ℂ b (f ((chartAt ℂ a).symm z)))))
    rw [hsymm z hz, (chartAt ℂ b).left_inv hfz, (hS₁M hz.2.2).2]
  have hsub2 : localExpr (⇑h) x '' (φ '' V) ⊆ ψ '' V' := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨pairExpr f a b z, hz.1.2, (hloc z hz).symm⟩
  have h3 : IsKQC (Function.invFunOn ψ V') (ψ '' V') 1 :=
    isKQC_one_of_conformal (hψ.isOpen hV'o) (hψ.symm hV'o)
  have h12 := thm7_1_comp h1 h2 subset_rfl
  have h123 := thm7_1_comp h12 h3 (by rw [image_comp]; exact hsub2)
  rw [one_mul, mul_one] at h123
  refine ⟨V, hVo, hzV, fun z hz => hz.1.1, ad_isKQC_congr h123 fun z hz => ?_⟩
  show pairExpr f a b z = Function.invFunOn ψ V' (localExpr (⇑h) x (φ z))
  rw [hloc z hz, hψ.2.1.leftInvOn_invFunOn hz.1.2]

section Glue

variable {U : Set Y} (hU : IsOpen U) {f : Y ≃ₜ Y} (hfid : ∀ y, y ∉ U → f y = y)
  {g : Y → X} (hgd : ∀ u ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g u)
  (hgi : ∀ u ∈ U, ∃ N ∈ 𝓝 u, InjOn g N) {h : X ≃ₜ X} {K : ℝ}
  (hK : IsKQuasiconformal K h) (hcomm : ∀ u ∈ U, g (f u) = h (g u))
include hU hfid hgd hgi hK hcomm

omit [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y] [IsManifold 𝓘(ℂ) 1 X] hU hgd hgi hK hcomm in
/-- A homeomorphism that is the identity off `U` preserves `U`. -/
theorem mem_of_id_off {u : Y} (hu : u ∈ U) : f u ∈ U := by
  by_contra hfu
  have h1 : f (f u) = f u := hfid _ hfu
  rw [f.injective h1] at hfu
  exact hfu hu

/-- The `U`-case: two-chart expressions are `K`-q.c. near chart images of points of `U`. -/
theorem exists_isKQC_pairExpr_nhd_of_mem {y : Y} (hy : y ∈ U) {a b : Y}
    (ha : y ∈ (chartAt ℂ a).source) (hb : f y ∈ (chartAt ℂ b).source) :
    ∃ V : Set ℂ, IsOpen V ∧ chartAt ℂ a y ∈ V ∧ V ⊆ pairDomain f a b ∧
      IsKQC (pairExpr f a b) V K := by
  have hfy : f y ∈ U := mem_of_id_off hfid hy
  have hev : ∀ {v : Y}, v ∈ U → ∀ᶠ w in 𝓝 v, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g w := fun hv =>
    Filter.mem_of_superset (hU.mem_nhds hv) fun w hw => hgd w hw
  exact exists_isKQC_pairExpr_nhd hK (hev hy) (hgi y hy) (hev hfy) (hgi _ hfy)
    (Filter.mem_of_superset (hU.mem_nhds hy) fun w hw => hcomm w hw) ha hb

/-- **Two-chart expressions of `f` are `K`-quasiconformal.** -/
theorem isKQC_pairExpr (a b : Y) : IsKQC (pairExpr f a b) (pairDomain f a b) K := by
  have hK1 : 1 ≤ K := hK.1
  refine s13x_removable (L := ∅) (isOpen_pairDomain f.continuous a b) hK1
    (isHomeomorphOnto_pairExpr f a b subset_rfl) MeasureTheory.measure_empty
    (Eventually.of_forall fun _ => by simp) (Eventually.of_forall fun _ => by simp)
    fun z hz => ?_
  have hz : z ∈ pairDomain f a b := hz.1
  set y := (chartAt ℂ a).symm z
  have hza : chartAt ℂ a y = z := (chartAt ℂ a).right_inv hz.1
  have hya : y ∈ (chartAt ℂ a).source := (chartAt ℂ a).map_target hz.1
  by_cases hy : y ∈ U
  · obtain ⟨V, hVo, hzV, hVD, hV⟩ :=
      exists_isKQC_pairExpr_nhd_of_mem hU hfid hgd hgi hK hcomm hy hya hz.2
    rw [hza] at hzV
    exact ⟨V, hVo, hzV, hVD, hV⟩
  -- `y ∉ U`: factor through the one-chart expression and a chart transition
  set W := pairDomain f a b ∩ pairDomain f a a
  have hWo : IsOpen W :=
    (isOpen_pairDomain f.continuous a b).inter (isOpen_pairDomain f.continuous a a)
  have hzW : z ∈ W := ⟨hz, hz.1, by
    show f y ∈ (chartAt ℂ a).source
    rw [hfid y hy]; exact hya⟩
  set E := pairExpr f a a
  set U' := W ∩ ((chartAt ℂ a).target ∩ (chartAt ℂ a).symm ⁻¹' U)
  have hU'o : IsOpen U' := hWo.inter ((chartAt ℂ a).isOpen_inter_preimage_symm hU)
  have hU'W : U' ⊆ W := inter_subset_left
  have hWa : W ⊆ pairDomain f a a := inter_subset_right
  have hEU' : IsKQC E U' K := by
    refine s13x_removable (L := ∅) hU'o hK1
      (isHomeomorphOnto_pairExpr f a a (hU'W.trans hWa)) MeasureTheory.measure_empty
      (Eventually.of_forall fun _ => by simp) (Eventually.of_forall fun _ => by simp)
      fun z' hz' => ?_
    have hz' : z' ∈ U' := hz'.1
    obtain ⟨V, hVo, hzV, hVD, hV⟩ := exists_isKQC_pairExpr_nhd_of_mem hU hfid hgd hgi hK
      hcomm hz'.2.2 ((chartAt ℂ a).map_target hz'.2.1) (hWa (hU'W hz')).2
    rw [(chartAt ℂ a).right_inv hz'.2.1] at hzV
    exact ⟨V ∩ U', hVo.inter hU'o, ⟨hzV, hz'⟩, inter_subset_right,
      nx_isKQC_restrict hV (hVo.inter hU'o) inter_subset_left⟩
  have hEW : IsKQC E W K := by
    refine isKQC_of_glueing hWo hU'W (isHomeomorphOnto_pairExpr f a a hWa) (fun z' hz' hz'U => ?_)
      hEU'
    have hy' : (chartAt ℂ a).symm z' ∉ U := fun h' => hz'U ⟨hz', hz'.1.1, h'⟩
    show chartAt ℂ a (f ((chartAt ℂ a).symm z')) = z'
    rw [hfid _ hy', (chartAt ℂ a).right_inv hz'.1.1]
  -- the chart transition
  have hT := isConformalOnto_pairExpr (φ := (id : Y → Y)) (S := univ)
    (fun v _ => mdifferentiableAt_id) (injOn_id _) a b
  have hTo : IsOpen (pairDomain (id : Y → Y) a b ∩ (chartAt ℂ a).symm ⁻¹' univ) :=
    isOpen_pairDomain_inter isOpen_univ continuousOn_id a b
  have hT1 := isKQC_one_of_conformal hTo hT
  have hEWsub : E '' W ⊆ pairDomain (id : Y → Y) a b ∩ (chartAt ℂ a).symm ⁻¹' univ := by
    rintro _ ⟨z', hz', rfl⟩
    have h1 : f ((chartAt ℂ a).symm z') ∈ (chartAt ℂ a).source := hz'.2.2
    refine ⟨⟨(chartAt ℂ a).map_source h1, ?_⟩, mem_univ _⟩
    show (chartAt ℂ a).symm (chartAt ℂ a (f ((chartAt ℂ a).symm z'))) ∈ (chartAt ℂ b).source
    rw [(chartAt ℂ a).left_inv h1]
    exact hz'.1.2
  have hcompW := thm7_1_comp hEW hT1 hEWsub
  rw [mul_one] at hcompW
  refine ⟨W, hWo, hzW, inter_subset_left, ad_isKQC_congr hcompW fun z' hz' => ?_⟩
  show chartAt ℂ b (f ((chartAt ℂ a).symm z')) =
    chartAt ℂ b (id ((chartAt ℂ a).symm (chartAt ℂ a (f ((chartAt ℂ a).symm z')))))
  rw [id, (chartAt ℂ a).left_inv hz'.2.2]

/-- **T5.** Let `U ⊆ Y` be open, `g : Y → X` holomorphic and locally injective on `U`, and
`h : X ≃ₜ X` `K`-quasiconformal. A homeomorphism `f` of `Y` which is the identity off `U` and
satisfies `g ∘ f = h ∘ g` on `U` is `K`-quasiconformal. -/
theorem isKQuasiconformal_of_comm : IsKQuasiconformal K f :=
  ⟨hK.1, fun x => isKQC_pairExpr hU hfid hgd hgi hK hcomm x (f x)⟩

end Glue

end Charts

end Thurston.MS
