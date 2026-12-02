module

public import Thurston.Teichmuller.PullbackArea

@[expose] public section

/-! # Pullback area on measurable subsets of embedded chart domains -/

open Set Filter Function MeasureTheory LiZhongQC
open scoped Topology Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

/-- The area on a measurable set in an embedded holomorphic chart is the sum
of the areas of measurable preferred-chart pieces in its actual image. -/
theorem exists_chart_pieces_pullback_area_cover_on {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q) {e : ℂ → X}
    {U : Set ℂ} (hU : IsOpen U) (hed : ∀ z ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e z)
    (hinj : InjOn e U) {W : Set ℂ} (hW : MeasurableSet W) (hWU : W ⊆ U) :
    ∃ (Q : ℕ → Set X) (p : ℕ → X), Pairwise (Disjoint on Q) ∧
      (∀ n, Q n ⊆ e '' W) ∧ (∀ n, Q n ⊆ (chartAt ℂ (p n)).source) ∧
      (∀ n, MeasurableSet (chartAt ℂ (p n) '' Q n)) ∧ (⋃ n, Q n) = e '' W ∧
      (∫⁻ z in W, ENNReal.ofReal ‖pbQD q e z z‖) =
        ∑' n, ∫⁻ y in chartAt ℂ (p n) '' Q n, ENNReal.ofReal ‖q (p n) y‖ := by
  classical
  have hec : ContinuousOn e U := fun z hz => (hed z hz).continuousAt.continuousWithinAt
  set D : U → Set ℂ := fun z => U ∩ e ⁻¹' (chartAt ℂ (e z)).source with hD
  have hDo : ∀ z, IsOpen (D z) := fun z =>
    hec.isOpen_inter_preimage hU (chartAt ℂ (e z)).open_source
  have hDU : (⋃ z, D z) = U := by
    apply subset_antisymm
    · exact iUnion_subset fun z => inter_subset_left
    · intro z hz
      exact mem_iUnion.2 ⟨⟨z, hz⟩, hz, mem_chart_source ℂ (e z)⟩
  rcases U.eq_empty_or_nonempty with hU0 | hUne
  · have hW0 : W = ∅ := subset_empty_iff.1 (hU0 ▸ hWU)
    exact ⟨fun _ => ∅, fun _ => e 0, fun _ _ _ => by simp, by simp, by simp, by simp, by simp [hW0],
      by simp [hW0]⟩
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable D hDo
  have hTne : T.Nonempty := by
    obtain ⟨z, hz⟩ := hUne
    rw [← hDU, ← hTU] at hz
    obtain ⟨i, hi, -⟩ := mem_iUnion₂.1 hz
    exact ⟨i, hi⟩
  obtain ⟨f, hf⟩ := hTc.exists_eq_range hTne
  set Dn : ℕ → Set ℂ := fun n => D (f n) with hDn
  have hDnU : (⋃ n, Dn n) = U := by
    rw [← hDU, ← hTU, hf]
    ext z; simp [hDn]
  set s : ℕ → Set ℂ := fun n => disjointed Dn n ∩ W with hs
  have hsm : ∀ n, MeasurableSet (s n) := fun n =>
    (MeasurableSet.disjointed (fun n => (hDo (f n)).measurableSet) n).inter hW
  have hsD : ∀ n, s n ⊆ Dn n := fun n => inter_subset_left.trans (disjointed_subset Dn n)
  have hsU : (⋃ n, s n) = W := by
    simp only [hs, ← iUnion_inter, iUnion_disjointed, hDnU, inter_eq_right.2 hWU]
  have hsd : Pairwise (Disjoint on s) := fun i j hij =>
    (disjoint_disjointed Dn hij).mono inter_subset_left inter_subset_left
  set z : ℕ → ℂ := fun n => (f n : ℂ) with hz
  have hzU : ∀ n, z n ∈ U := fun n => (f n).2
  -- the charts of `ℂ` are the identity
  have hch : ∀ w : ℂ, chartAt ℂ w = OpenPartialHomeomorph.refl ℂ := fun w => chartAt_self_eq
  have hpbDom : ∀ n, ∀ w ∈ s n, w ∈ pbDom e U (z n) := by
    intro n w hw
    have hw' := hsD n hw
    refine mem_pbDom_iff.2 ⟨by simp [hch], ?_, ?_⟩
    · simpa [hch] using hw'.1
    · simpa [hch] using hw'.2
  have hpbLocal : ∀ n, ∀ w, pbLocal e (z n) w = chartAt ℂ (e (z n)) (e w) := by
    intro n w; simp [pbLocal, hch]
  -- step 1: change of base point
  have hbase : ∀ n, ∀ w ∈ s n, pbQD q e w w = pbQD q e (z n) w := by
    intro n w hw
    have hw' := hsD n hw
    have hwU : w ∈ pbDom e U w :=
      mem_pbDom_iff.2 ⟨by simp [hch], by simpa [hch] using hw'.1,
        by simpa [hch] using mem_chart_source ℂ (e w)⟩
    have h := pbQD_law hq hU hec hed (p := z n) (p' := w) hwU (by simp [hch])
      (by simpa [hch] using hw'.2)
    have htr : chartTransition (z n) w = id := by
      funext u; simp [chartTransition, hch]
    rw [h, htr, deriv_id, one_pow, mul_one]
    rfl
  -- step 2: change of variables
  have hinjn : ∀ n, InjOn (pbLocal e (z n)) (s n) := by
    intro n a ha b hb hab
    rw [hpbLocal, hpbLocal] at hab
    have h1 := (chartAt ℂ (e (z n))).injOn (hsD n ha).2 (hsD n hb).2 hab
    exact hinj (hsD n ha).1 (hsD n hb).1 h1
  have hcv : ∀ n, ∫⁻ w in s n, ENNReal.ofReal ‖pbQD q e w w‖ =
      ∫⁻ y in chartAt ℂ (e (z n)) '' (e '' s n), ENNReal.ofReal ‖q (e (z n)) y‖ := by
    intro n
    rw [setLIntegral_congr_fun (hsm n) (fun w hw => by rw [hbase n w hw]),
      lintegral_pbQD_eq hed hU hec (hsm n) (hpbDom n) (hinjn n)]
    rw [image_image, image_congr fun w _ => hpbLocal n w]
  -- step 3: sum over disjoint chart pieces
  have hdisj : Pairwise (Disjoint on fun n => e '' s n) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    have := hinj (hsD j hb).1 (hsD i ha).1 hab
    subst this
    exact Set.disjoint_left.1 (hsd hij) ha hb
  have hQs : ∀ n, e '' s n ⊆ (chartAt ℂ (e (z n))).source := by
    rintro n _ ⟨w, hw, rfl⟩; exact (hsD n hw).2
  have hQm : ∀ n, MeasurableSet (chartAt ℂ (e (z n)) '' (e '' s n)) := by
    intro n
    rw [image_image, ← image_congr fun w _ => hpbLocal n w]
    refine (hsm n).image_of_continuousOn_injOn ?_ (hinjn n)
    exact ((differentiableOn_pbLocal hed (z n)).continuousOn).mono (hpbDom n)
  refine ⟨fun n => e '' s n, fun n => e (z n), hdisj,
    fun n => image_mono inter_subset_right, hQs, hQm, ?_, ?_⟩
  · rw [← image_iUnion, hsU]
  · calc ∫⁻ w in W, ENNReal.ofReal ‖pbQD q e w w‖
        = ∑' n, ∫⁻ w in s n, ENNReal.ofReal ‖pbQD q e w w‖ := by
          rw [← hsU, lintegral_iUnion hsm hsd]
      _ = ∑' n, ∫⁻ y in chartAt ℂ (e (z n)) '' (e '' s n), ENNReal.ofReal ‖q (e (z n)) y‖ :=
          tsum_congr hcv

/-- The pullback area decomposition, with just the inclusion of its pieces
recorded. -/
theorem exists_chart_pieces_pullback_area_on {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q) {e : ℂ → X}
    {U : Set ℂ} (hU : IsOpen U) (hed : ∀ z ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e z)
    (hinj : InjOn e U) {W : Set ℂ} (hW : MeasurableSet W) (hWU : W ⊆ U) :
    ∃ (Q : ℕ → Set X) (p : ℕ → X), Pairwise (Disjoint on Q) ∧
      (∀ n, Q n ⊆ e '' W) ∧ (∀ n, Q n ⊆ (chartAt ℂ (p n)).source) ∧
      (∀ n, MeasurableSet (chartAt ℂ (p n) '' Q n)) ∧
      (∫⁻ z in W, ENNReal.ofReal ‖pbQD q e z z‖) =
        ∑' n, ∫⁻ y in chartAt ℂ (p n) '' Q n, ENNReal.ofReal ‖q (p n) y‖ := by
  obtain ⟨Q, p, hpair, hsub, hchart, hmeas, -, harea⟩ :=
    exists_chart_pieces_pullback_area_cover_on hq hU hed hinj hW hWU
  exact ⟨Q, p, hpair, hsub, hchart, hmeas, harea⟩

/-- Summing absolute branch areas on measurable disjoint source images uses at
most the area of the original differential. -/
theorem tsum_lintegral_pbQD_le_quadDiffNorm_on {ι : Type*} [Countable ι]
    {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q) (e : ι → ℂ → X)
    {U W : ι → Set ℂ} (hU : ∀ i, IsOpen (U i)) (hW : ∀ i, MeasurableSet (W i))
    (hWU : ∀ i, W i ⊆ U i)
    (hed : ∀ i z, z ∈ U i → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (e i) z)
    (hinj : ∀ i, InjOn (e i) (U i)) (hd : Pairwise (Disjoint on fun i => e i '' W i)) :
    (∑' i, ∫⁻ z in W i, ENNReal.ofReal ‖pbQD q (e i) z z‖) ≤ quadDiffNorm q := by
  classical
  choose Q p hQPair hQU hQs hQm heq using
    fun i => exists_chart_pieces_pullback_area_on hq (hU i) (hed i) (hinj i) (hW i) (hWU i)
  have hpart : Pairwise (Disjoint on fun a : ι × ℕ => Q a.1 a.2) := by
    rintro ⟨i, m⟩ ⟨j, n⟩ h
    by_cases hij : i = j
    · subst j
      have hmn : m ≠ n := fun hmn => h (by simp [hmn])
      exact hQPair i hmn
    · exact (hd hij).mono (hQU i m) (hQU j n)
  simp_rw [heq]
  let I : ι × ℕ → ℝ≥0∞ := fun a =>
    ∫⁻ y in chartAt ℂ (p a.1 a.2) '' Q a.1 a.2, ENNReal.ofReal ‖q (p a.1 a.2) y‖
  change (∑' i, ∑' n, I (i, n)) ≤ _
  rw [← (tsum_prod' (f := I))]
  exact tsum_lintegral_le_quadDiffNorm hq hpart
    (fun a : ι × ℕ => hQs a.1 a.2) (fun a : ι × ℕ => hQm a.1 a.2)

end Thurston
