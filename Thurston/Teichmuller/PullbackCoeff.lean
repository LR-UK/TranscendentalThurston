module

public import Thurston.Teichmuller.BeltramiHolomorphic
public import Thurston.Analysis.DilatationLaws

@[expose] public section

/-! # The Beltrami coefficient of a locally quasiconformal map (stage 2, step 7)

Let `G : S → Y` be continuous on an open `V ⊆ S` and locally `K`-quasiconformal there in the
preferred charts (`IsLocallyKQCOn`). Its **pullback coefficient** in the chart at `x` is
`pbCoeff G V x z = μ_{chartAt (G q) ∘ G ∘ (chartAt x)⁻¹}(z)` for `q = (chartAt x)⁻¹ z ∈ V`, and `0`
otherwise.

* `exists_local_pbCoeff`: near each point the coefficient is, pointwise, the dilatation of one
  fixed `K`-quasiconformal chart expression. This uses the total left law for the target chart
  transitions.
* Measurability and the bound `(K - 1)/(K + 1)` almost everywhere follow from a countable cover.
* The transformation law on chart overlaps holds pointwise (total right law).

Hence `pbData` is `BeltramiData S`, and `G` is holomorphic on `V` for the Beltrami surface
(`mdifferentiableAt_pbData`).
-/

universe u v

open MeasureTheory Filter Set Function Complex LiZhongQC TopologicalSpace
open scoped Topology ComplexConjugate Manifold ContDiff

noncomputable section

namespace Thurston

section Transition

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]

/-- Chart transitions have a nonzero strict complex derivative. -/
theorem hasStrictDerivAt_chart_transition (a b : X) {z : ℂ}
    (hz : z ∈ chartDomain (chartAt ℂ a) (chartAt ℂ b) (id : X → X)) :
    HasStrictDerivAt (chartAt ℂ b ∘ (chartAt ℂ a).symm)
        (deriv (chartAt ℂ b ∘ (chartAt ℂ a).symm) z) z ∧
      deriv (chartAt ℂ b ∘ (chartAt ℂ a).symm) z ≠ 0 := by
  have hT := isConformalOnto_transition
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) a)
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) b)
  have ho := isOpen_chartDomain continuous_id (chartAt ℂ a) (chartAt ℂ b)
  exact ⟨(hT.1.analyticAt (ho.mem_nhds hz)).hasStrictDerivAt,
    TauCeti.deriv_ne_zero_of_injOn hT.1 ho hT.2.1 hz⟩

end Transition

section Coeff

variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S]
  {Y : Type v} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y]

/-- `G` is `K`-quasiconformal near every point of `V`, in the preferred charts. -/
def IsLocallyKQCOn (K : ℝ) (G : S → Y) (V : Set S) : Prop :=
  ∀ q ∈ V, ∃ O : Set ℂ, IsOpen O ∧ chartAt ℂ q q ∈ O ∧
    O ⊆ chartDomain (chartAt ℂ q) (chartAt ℂ (G q)) G ∧ (chartAt ℂ q).symm '' O ⊆ V ∧
    IsKQC (chartExpr (chartAt ℂ q) (chartAt ℂ (G q)) G) O K

/-- The chart image of `V` in the chart at `x`. -/
def vPart (V : Set S) (x : S) : Set ℂ := (chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' V

omit [IsManifold 𝓘(ℂ) 1 S] in
theorem isOpen_vPart {V : Set S} (hV : IsOpen V) (x : S) : IsOpen (vPart V x) :=
  (chartAt ℂ x).isOpen_inter_preimage_symm hV

/-- The pullback coefficient of `G` on `V`, in the chart at `x`. -/
def pbCoeff (G : S → Y) (V : Set S) (x : S) (z : ℂ) : ℂ := by
  classical
  exact if z ∈ vPart V x then
    complexDilatation (chartExpr (chartAt ℂ x) (chartAt ℂ (G ((chartAt ℂ x).symm z))) G) z
  else 0

omit [IsManifold 𝓘(ℂ) 1 S] [IsManifold 𝓘(ℂ) 1 Y] in
theorem pbCoeff_of_mem {G : S → Y} {V : Set S} {x : S} {z : ℂ} (hz : z ∈ vPart V x) :
    pbCoeff G V x z =
      complexDilatation (chartExpr (chartAt ℂ x) (chartAt ℂ (G ((chartAt ℂ x).symm z))) G) z := by
  simp [pbCoeff, hz]

omit [IsManifold 𝓘(ℂ) 1 S] [IsManifold 𝓘(ℂ) 1 Y] in
theorem pbCoeff_of_not_mem {G : S → Y} {V : Set S} {x : S} {z : ℂ} (hz : z ∉ vPart V x) :
    pbCoeff G V x z = 0 := by
  simp [pbCoeff, hz]

/-- **Local form of the pullback coefficient.** -/
theorem exists_local_pbCoeff {K : ℝ} {G : S → Y} {V : Set S} (hV : IsOpen V)
    (hG : ContinuousOn G V) (hloc : IsLocallyKQCOn K G V) (x : S) {z₀ : ℂ}
    (hz₀ : z₀ ∈ vPart V x) :
    ∃ O : Set ℂ, IsOpen O ∧ z₀ ∈ O ∧ O ⊆ vPart V x ∧
      O ⊆ chartDomain (chartAt ℂ x) (chartAt ℂ (G ((chartAt ℂ x).symm z₀))) G ∧
      IsKQC (chartExpr (chartAt ℂ x) (chartAt ℂ (G ((chartAt ℂ x).symm z₀))) G) O K ∧
      EqOn (pbCoeff G V x)
        (complexDilatation (chartExpr (chartAt ℂ x) (chartAt ℂ (G ((chartAt ℂ x).symm z₀))) G))
        O := by
  set ex := chartAt ℂ x with hex
  set q := ex.symm z₀ with hq
  set eq := chartAt ℂ q with heqdef
  set ey := chartAt ℂ (G q) with hey
  obtain ⟨Oq, hOqo, hqOq, hOqD, hOqV, hE⟩ := hloc q hz₀.2
  set Sx : ℂ → ℂ := eq ∘ ex.symm with hSx
  have hDo : IsOpen (chartDomain ex eq (id : S → S)) := isOpen_chartDomain continuous_id ex eq
  have hScont : ContinuousOn Sx (chartDomain ex eq (id : S → S)) :=
    (ex.symm ≫ₕ eq).continuousOn
  set O := chartDomain ex eq (id : S → S) ∩ Sx ⁻¹' Oq with hO
  have hOo : IsOpen O := hScont.isOpen_inter_preimage hDo hOqo
  -- unpacking membership in `O`
  have hmem : ∀ z ∈ O, z ∈ ex.target ∧ ex.symm z ∈ eq.source ∧ eq (ex.symm z) ∈ Oq :=
    fun z hz => ⟨hz.1.1, hz.1.2, hz.2⟩
  have hback : ∀ z ∈ O, eq.symm (eq (ex.symm z)) = ex.symm z := fun z hz =>
    eq.left_inv (hmem z hz).2.1
  have hOV : O ⊆ vPart V x := fun z hz => by
    refine ⟨(hmem z hz).1, ?_⟩
    show ex.symm z ∈ V
    rw [← hback z hz]
    exact hOqV ⟨_, (hmem z hz).2.2, rfl⟩
  have hOD : O ⊆ chartDomain ex ey G := fun z hz => by
    refine ⟨(hmem z hz).1, ?_⟩
    have h := (hOqD (hmem z hz).2.2).2
    simp only [mem_preimage] at h ⊢
    rwa [hback z hz] at h
  have hz₀O : z₀ ∈ O := ⟨⟨hz₀.1, by simp [hq, heqdef, mem_chart_source]⟩, by
    show eq (ex.symm z₀) ∈ Oq
    exact hqOq⟩
  -- `F = E ∘ Sx` on `O`
  set F := chartExpr ex ey G with hF
  have hFeq : EqOn F (chartExpr eq ey G ∘ Sx) O := fun z hz => by
    simp only [hF, chartExpr, Function.comp_apply, hSx]
    rw [hback z hz]
  have hSqc : IsKQC Sx O 1 :=
    t3b_isKQC_restrict (isKQC_one_transition
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) x)
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) q)) hOo inter_subset_left
  have hFqc : IsKQC F O K := by
    have h := thm7_1_comp hSqc hE (by rintro _ ⟨z, hz, rfl⟩; exact (hmem z hz).2.2)
    rw [one_mul] at h
    exact ad_isKQC_congr h hFeq
  refine ⟨O, hOo, hz₀O, hOV, hOD, hFqc, fun z hz => ?_⟩
  -- pointwise identification of the coefficient
  set p := ex.symm z with hp
  have hpV : p ∈ V := (hOV hz).2
  set ez := chartAt ℂ (G p) with hez
  rw [pbCoeff_of_mem (hOV hz)]
  have hFz : F z ∈ chartDomain ey ez (id : Y → Y) := by
    refine ⟨ey.map_source (hOD hz).2, ?_⟩
    simp only [mem_preimage, id_eq, hF, chartExpr, Function.comp_apply]
    rw [ey.left_inv (hOD hz).2]
    exact mem_chart_source ℂ (G p)
  obtain ⟨hTs, hT0⟩ := hasStrictDerivAt_chart_transition (G q) (G p) hFz
  have hFc : ContinuousAt F z := (hFqc.2.2.1.1 z hz).continuousAt (hOo.mem_nhds hz)
  -- `chartExpr ex ez G = T ∘ F` near `z`
  have hGp : ContinuousAt (G ∘ ex.symm) z :=
    (hG.continuousAt (hV.mem_nhds hpV)).comp (ex.continuousAt_symm (hmem z hz).1)
  have hnear : ∀ᶠ z' in 𝓝 z, z' ∈ O ∧ G (ex.symm z') ∈ ez.source :=
    Filter.Eventually.and (show ∀ᶠ z' in 𝓝 z, z' ∈ O from hOo.mem_nhds hz)
      (show ∀ᶠ z' in 𝓝 z, G (ex.symm z') ∈ ez.source from
        hGp.preimage_mem_nhds (ez.open_source.mem_nhds (mem_chart_source ℂ (G p))))
  have hge : chartExpr ex ez G =ᶠ[𝓝 z] (ez ∘ ey.symm) ∘ F :=
    hnear.mono fun z' hz' => by
      simp only [chartExpr, hF, Function.comp_apply]
      rw [ey.left_inv (hOD hz'.1).2]
  rw [complexDilatation_congr hge]
  exact complexDilatation_comp_left hTs hT0 hFc

/-- **A countable cover by local pieces.** -/
theorem exists_countable_pbCoeff_cover {K : ℝ} {G : S → Y} {V : Set S} (hV : IsOpen V)
    (hG : ContinuousOn G V) (hloc : IsLocallyKQCOn K G V) (x : S) :
    ∃ (ι : Type) (_ : Countable ι) (O : ι → Set ℂ) (F : ι → ℂ → ℂ), (∀ i, IsOpen (O i)) ∧
      (⋃ i, O i) = vPart V x ∧ (∀ i, IsKQC (F i) (O i) K) ∧
      ∀ i, EqOn (pbCoeff G V x) (complexDilatation (F i)) (O i) := by
  have h := fun z : vPart V x => exists_local_pbCoeff hV hG hloc x z.2
  choose O hOo hzO hOV _hOD hqc heq using h
  obtain ⟨T, hT, hTU⟩ := isOpen_iUnion_countable O hOo
  refine ⟨T, hT.to_subtype, fun i => O i, fun i => _, fun i => hOo i, ?_, fun i => hqc i,
    fun i => heq i⟩
  apply Subset.antisymm
  · exact iUnion_subset fun i => hOV i
  · intro z hz
    have hz' : z ∈ ⋃ i, O i := mem_iUnion.2 ⟨⟨z, hz⟩, hzO _⟩
    rw [← hTU] at hz'
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 hz'
    exact mem_iUnion.2 ⟨⟨i, hi⟩, hzi⟩

/-- **The bound** `‖μ‖ ≤ (K - 1)/(K + 1)` almost everywhere. -/
theorem ae_norm_pbCoeff_le {K : ℝ} (hK : 1 ≤ K) {G : S → Y} {V : Set S} (hV : IsOpen V)
    (hG : ContinuousOn G V) (hloc : IsLocallyKQCOn K G V) (x : S) :
    ∀ᵐ z ∂volume, ‖pbCoeff G V x z‖ ≤ (K - 1) / (K + 1) := by
  obtain ⟨ι, _, O, F, -, hU, hqc, heq⟩ := exists_countable_pbCoeff_cover hV hG hloc x
  have hall : ∀ᵐ z ∂volume, ∀ i, z ∈ O i → ‖complexDilatation (F i) z‖ ≤ (K - 1) / (K + 1) :=
    ae_all_iff.2 fun i => ae_imp_of_ae_restrict (isKQC_maxDilatation_le (hqc i)).2
  filter_upwards [hall] with z hz
  by_cases hzV : z ∈ vPart V x
  · rw [← hU] at hzV
    obtain ⟨i, hi⟩ := mem_iUnion.1 hzV
    rw [heq i hi]
    exact hz i hi
  · rw [pbCoeff_of_not_mem hzV, norm_zero]
    exact div_nonneg (by linarith) (by linarith)

/-- **Measurability** of the pullback coefficient. -/
theorem aestronglyMeasurable_pbCoeff {K : ℝ} {G : S → Y} {V : Set S} (hV : IsOpen V)
    (hG : ContinuousOn G V) (hloc : IsLocallyKQCOn K G V) (x : S) :
    AEStronglyMeasurable (pbCoeff G V x) volume := by
  obtain ⟨ι, _, O, F, hOo, hU, -, heq⟩ := exists_countable_pbCoeff_cover hV hG hloc x
  have hind : (vPart V x).indicator (pbCoeff G V x) = pbCoeff G V x := by
    refine indicator_eq_self.2 fun z hz => ?_
    by_contra hzV
    exact hz (pbCoeff_of_not_mem hzV)
  rw [← hind, aestronglyMeasurable_indicator_iff (isOpen_vPart hV x).measurableSet, ← hU,
    aestronglyMeasurable_iUnion_iff]
  intro i
  refine (measurable_complexDilatation (F i)).aestronglyMeasurable.congr ?_
  refine (ae_restrict_iff' (hOo i).measurableSet).2 (Eventually.of_forall fun z hz => ?_)
  exact (heq i hz).symm

/-- **The transformation law**, pointwise on chart overlaps. -/
theorem pbCoeff_compat {G : S → Y} {V : Set S} (x y : S) {z : ℂ}
    (hz : z ∈ ((chartAt ℂ x).symm ≫ₕ chartAt ℂ y).source) :
    pbCoeff G V x z = pbCoeff G V y ((chartAt ℂ y ∘ (chartAt ℂ x).symm) z) *
      (conj (deriv (chartAt ℂ y ∘ (chartAt ℂ x).symm) z) /
        deriv (chartAt ℂ y ∘ (chartAt ℂ x).symm) z) := by
  set ex := chartAt ℂ x with hex
  set ey := chartAt ℂ y with hey
  have hz' : z ∈ chartDomain ex ey (id : S → S) := hz
  have hzt : z ∈ ex.target := hz'.1
  have hpy : ex.symm z ∈ ey.source := hz'.2
  have hTz : (ey ∘ ex.symm) z ∈ ey.target := ey.map_source hpy
  have hback : ey.symm ((ey ∘ ex.symm) z) = ex.symm z := ey.left_inv hpy
  by_cases hpV : ex.symm z ∈ V
  · have hzx : z ∈ vPart V x := ⟨hzt, hpV⟩
    have hzy : (ey ∘ ex.symm) z ∈ vPart V y := ⟨hTz, by
      show ey.symm ((ey ∘ ex.symm) z) ∈ V
      rw [hback]; exact hpV⟩
    rw [pbCoeff_of_mem hzx, pbCoeff_of_mem hzy, hback]
    set c := chartAt ℂ (G (ex.symm z))
    have hopen : IsOpen (chartDomain ex ey (id : S → S)) := isOpen_chartDomain continuous_id ex ey
    have hge : chartExpr ex c G =ᶠ[𝓝 z] chartExpr ey c G ∘ (ey ∘ ex.symm) :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hz') fun z' hz'' => by
        simp only [chartExpr, Function.comp_apply]
        rw [ey.left_inv (show ex.symm z' ∈ ey.source from hz''.2)]
    obtain ⟨hTs, hT0⟩ := hasStrictDerivAt_chart_transition x y hz'
    rw [complexDilatation_congr hge]
    exact complexDilatation_comp_right hTs hT0
  · have hzx : z ∉ vPart V x := fun h => hpV h.2
    have hzy : (ey ∘ ex.symm) z ∉ vPart V y := fun h => hpV (by rw [← hback]; exact h.2)
    rw [pbCoeff_of_not_mem hzx, pbCoeff_of_not_mem hzy, zero_mul]

/-- **The pulled-back measurable conformal structure.** -/
def pbData {K : ℝ} (hK : 1 ≤ K) {G : S → Y} {V : Set S} (hV : IsOpen V)
    (hG : ContinuousOn G V) (hloc : IsLocallyKQCOn K G V) : BeltramiData S where
  μ := pbCoeff G V
  k := (K - 1) / (K + 1)
  k_nonneg := div_nonneg (by linarith) (by linarith)
  k_lt_one := (div_lt_one (by linarith)).2 (by linarith)
  meas := aestronglyMeasurable_pbCoeff hV hG hloc
  bound := ae_norm_pbCoeff_le hK hV hG hloc
  compat x y := Eventually.of_forall fun _ hz => pbCoeff_compat x y hz

/-- **`G` is holomorphic on `V` for the pulled-back structure.** -/
theorem mdifferentiableAt_pbData {K : ℝ} (hK : 1 ≤ K) {G : S → Y} {V : Set S}
    (hV : IsOpen V) (hG : ContinuousOn G V) (hloc : IsLocallyKQCOn K G V) {p : S} (hp : p ∈ V) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
      (G ∘ (BeltramiSurface.toSurface (pbData hK hV hG hloc)).symm)
      (BeltramiSurface.toSurface (pbData hK hV hG hloc) p) := by
  have hz₀ : chartAt ℂ p p ∈ vPart V p := ⟨(chartAt ℂ p).map_source (mem_chart_source ℂ p), by
    show (chartAt ℂ p).symm (chartAt ℂ p p) ∈ V
    rw [(chartAt ℂ p).left_inv (mem_chart_source ℂ p)]; exact hp⟩
  obtain ⟨O, hOo, hpO, -, hOD, hqc, heq⟩ := exists_local_pbCoeff hV hG hloc p hz₀
  have hq : (chartAt ℂ p).symm (chartAt ℂ p p) = p := (chartAt ℂ p).left_inv (mem_chart_source ℂ p)
  rw [hq] at hOD hqc heq
  exact (pbData hK hV hG hloc).mdifferentiableAt_comp_toSurface_symm
    (hG.continuousAt (hV.mem_nhds hp)) hOD hpO hqc
    (Eventually.of_forall fun z hz => (heq hz).symm)

end Coeff

end Thurston

end
