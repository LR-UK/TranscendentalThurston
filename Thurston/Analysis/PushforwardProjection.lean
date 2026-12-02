module

public import Thurston.Analysis.BranchProjectionMeasure
public import Thurston.Analysis.PushforwardArea

@[expose] public section

/-! # Global signed projection of the actual holomorphic pushforward -/

open Set Function Filter Topology Metric MeasureTheory LiZhongQC
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

variable {Y X : Type*} [TopologicalSpace Y] [SecondCountableTopology Y] [Nonempty Y]
  [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] [MeasurableSpace Y] [BorelSpace Y]
  [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [SecondCountableTopology X] [Nonempty X]

/-- The phase is integrable for a finite-area source differential. -/
theorem integrable_liftedQuadraticPhase {q : X → ℂ → ℂ} {r : Y → ℂ → ℂ}
    (hr : IsHolQuadDiff r) (hrf : quadDiffNorm r ≠ ⊤)
    {G : Y → X} {V : Set Y} (hm : Measurable (liftedQuadraticPhase q r G V)) :
    Integrable (liftedQuadraticPhase q r G V) (quadAreaMeasure r) := by
  classical
  letI : IsFiniteMeasure (quadAreaMeasure r) := ⟨by rw [quadAreaMeasure_univ hr]; exact hrf.lt_top⟩
  apply (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
  apply Eventually.of_forall
  intro y
  by_cases hy : y ∈ V
  · rw [Real.norm_eq_abs, liftedQuadraticPhase, indicator_of_mem hy]
    exact abs_quadraticPhase_le_one _ _
  · simp [liftedQuadraticPhase, hy]

/-- A countable chart partition whose pieces lie inside coordinate
balls. Its choice may be shared by several different coverings. -/
theorem exists_buffered_projection_partition :
    ∃ (x : ℕ → X) (P : ℕ → Set X) (R : ℕ → ℝ), IsChartPartition X x P ∧
      (∀ i, 0 < R i) ∧
      (∀ i, ball (chartAt ℂ (x i) (x i)) (R i) ⊆ (chartAt ℂ (x i)).target) ∧
      ∀ i, P i ⊆ (chartAt ℂ (x i)).source ∩
        chartAt ℂ (x i) ⁻¹' ball (chartAt ℂ (x i) (x i)) (R i) := by
  classical
  have hex (a : X) : ∃ R > 0, ball (chartAt ℂ a a) R ⊆ (chartAt ℂ a).target :=
    mem_nhds_iff.1 ((chartAt ℂ a).open_target.mem_nhds ((chartAt ℂ a).map_source (mem_chart_source ℂ a)))
  choose R hR hD using hex
  let U (a : X) := (chartAt ℂ a).source ∩ chartAt ℂ a ⁻¹' ball (chartAt ℂ a a) (R a)
  have hUo a : IsOpen (U a) := (chartAt ℂ a).isOpen_inter_preimage isOpen_ball
  have hUU a : a ∈ U a := ⟨mem_chart_source ℂ a, mem_ball_self (hR a)⟩
  obtain ⟨x, P, hP, hPU⟩ := s82cmp_exists_chartPartition U hUo hUU (fun _ => inter_subset_left)
  exact ⟨x, P, R ∘ x, hP, fun i => hR (x i), fun i => hD (x i), hPU⟩

/-- The target signed projection integral equals the integral along the
lifted direction in any fixed buffered chart partition. -/
theorem pushforward_projection_eq_of_buffered_partition {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q)
    {r : Y → ℂ → ℂ} (hr : IsHolQuadDiff r) (hrf : quadDiffNorm r ≠ ⊤)
    {G : Y → X} {V : Set Y} (hV : IsOpen V)
    (hcov : IsCoveringMap (fun y : V => G y))
    (hG : ∀ y ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G y)
    (hPhase : Measurable (liftedQuadraticPhase q r G V))
    (x : ℕ → X) (P : ℕ → Set X) (R : ℕ → ℝ) (hP : IsChartPartition X x P)
    (hR : ∀ i, 0 < R i)
    (hD : ∀ i, ball (chartAt ℂ (x i) (x i)) (R i) ⊆ (chartAt ℂ (x i)).target)
    (hPU : ∀ i, P i ⊆ (chartAt ℂ (x i)).source ∩
      chartAt ℂ (x i) ⁻¹' ball (chartAt ℂ (x i) (x i)) (R i)) :
    (∑' i, ∫ z in chartAt ℂ (x i) '' P i, quadraticProjection (q (x i) z)
      (pushforwardQD r G V (x i) z)) =
      ∫ y in V, liftedQuadraticPhase q r G V y ∂quadAreaMeasure r := by
  classical
  let p : V → X := fun y => G y
  let I (i : ℕ) := p ⁻¹' {((chartAt ℂ (x i)).symm (chartAt ℂ (x i) (x i)))}
  let B (i : ℕ) := ball (chartAt ℂ (x i) (x i)) (R i)
  let W (i : ℕ) := chartAt ℂ (x i) '' P i
  have hWB (i : ℕ) : W i ⊆ B i := by
    rintro _ ⟨a, ha, rfl⟩
    exact (hPU i ha).2
  haveI (i : ℕ) : Countable (I i) := hcov.countable_fibre _
  choose b hb hbi hd hU' hsum using fun i =>
    exists_pushforwardQD_eq_tsum_pbQD_on_ball (q := r) hV hcov hG (x i) (hR i) (hD i)
  have hmem (i : ℕ) (j : I i) (z : ℂ) (hz : z ∈ W i) : G (b i j z) ∈ P i := by
    have hp := (hb i j z (hWB i hz)).2.2
    obtain ⟨a, ha, rfl⟩ := hz
    rw [hp, (chartAt ℂ (x i)).left_inv ((hP.1 i).1 ha)]
    exact ha
  let E (a : Σ i, I i) := b a.1 a.2 '' W a.1
  have hpair : Pairwise (Disjoint on E) := by
    rintro ⟨i, a⟩ ⟨j, a'⟩ hne
    by_cases hij : i = j
    · subst j
      exact (hd i (fun h => hne (congrArg (Sigma.mk i) h))).mono
        (image_mono (hWB i)) (image_mono (hWB i))
    · rw [Function.onFun, Set.disjoint_left]
      rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', he⟩
      exact Set.disjoint_left.1 (hP.2.1 hij) (hmem i a z hz)
        (congrArg G he ▸ hmem j a' z' hz')
  have hUnion : (⋃ a, E a) = V := by
    ext y
    constructor
    · rintro hy
      obtain ⟨⟨i, j⟩, z, hz, rfl⟩ := mem_iUnion.1 hy
      exact (hb i j z (hWB i hz)).1
    · intro hy
      have hGy : G y ∈ ⋃ i, P i := hP.2.2.symm ▸ mem_univ _
      obtain ⟨i, hi⟩ := mem_iUnion.1 hGy
      let e := chartAt ℂ (x i)
      let z := e (G y)
      have hz : z ∈ W i := mem_image_of_mem _ hi
      have heq : e.symm z = G y := e.left_inv ((hP.1 i).1 hi)
      have hy' : y ∈ V ∩ G ⁻¹' ((chartAt ℂ (x i)).symm '' B i) :=
        ⟨hy, z, hWB i hz, heq⟩
      rw [← hU' i] at hy'
      obtain ⟨j, z', hz', hyeq⟩ := mem_iUnion.1 hy'
      have hp : e.symm z' = e.symm z := ((hb i j z' hz').2.2).symm.trans
        ((congrArg G hyeq).trans heq.symm)
      have hzz : z' = z := e.symm.injOn (hD i hz') (hD i (hWB i hz)) hp
      exact mem_iUnion.2 ⟨⟨i, j⟩, z, hz, hzz ▸ hyeq⟩
  let c (i : ℕ) (j : I i) (z : ℂ) := pbQD r (b i j) z z
  let F := liftedQuadraticPhase q r G V
  have hFm : Measurable F := hPhase
  have hFi : Integrable F (quadAreaMeasure r) := integrable_liftedQuadraticPhase hr hrf hFm
  have hArea := tsum_lintegral_pbQD_le_quadDiffNorm_on hr
    (fun a : Σ i, I i => b a.1 a.2) (U := fun a => B a.1) (W := fun a => W a.1)
    (fun _ => isOpen_ball) (fun a => (hP.1 a.1).2) (fun a => hWB a.1)
    (fun a z hz => (hb a.1 a.2 z hz).2.1) (fun a => hbi a.1 a.2) hpair
  have hArea' : ∀ i, (∑' j : I i, ∫⁻ z in W i, ‖c i j z‖ₑ) ≤ quadDiffNorm r := by
    rw [ENNReal.tsum_sigma'] at hArea
    intro i
    exact (le_tsum (fun i => ∑' j : I i, ∫⁻ z in W i, ‖c i j z‖ₑ) i).trans
      (by simpa only [ofReal_norm] using hArea)
  have hcm i j : AEStronglyMeasurable (c i j) (volume.restrict (W i)) := by
    have h := differentiableOn_pbQD_diagonal hr isOpen_ball (fun z hz => (hb i j z hz).2.1)
    exact (h.continuousOn.mono (hWB i)).aestronglyMeasurable (hP.1 i).2
  let J (i : ℕ) (j : I i) := ∫ z in W i, quadraticProjection (q (x i) z) (c i j z)
  have hE (a : Σ i, I i) : MeasurableSet (E a) ∧
      J a.1 a.2 = ∫ y in E a, F y ∂quadAreaMeasure r := by
    obtain ⟨i, j⟩ := a
    have hcint : Integrable (c i j) (volume.restrict (W i)) := ⟨hcm i j,
      hasFiniteIntegral_iff_eNorm.2 ((le_tsum (fun j : I i => ∫⁻ z in W i, ‖c i j z‖ₑ) j).trans_lt
        ((hArea' i).trans_lt hrf.lt_top))⟩
    have hprojInt : IntegrableOn (fun z => quadraticProjection (q (x i) z) (c i j z)) (W i) := by
      have hqm := measurable_coeff_of_isHolQuadDiff hq (x i)
      have hu : Measurable (fun z => star (q (x i) z) / (‖q (x i) z‖ : ℂ)) :=
        (continuous_star.measurable.comp hqm).div (Complex.continuous_ofReal.measurable.comp hqm.norm)
      apply hcint.norm.mono' ?_ (Eventually.of_forall fun z => ?_)
      · exact Complex.continuous_re.comp_aestronglyMeasurable
          (hu.aestronglyMeasurable.mul (hcm i j))
      · rw [Real.norm_eq_abs]
        exact abs_quadraticProjection_le_norm _ _
    exact setIntegral_branchProjection_eq_intrinsic hq hr (x i) isOpen_ball (hD i) (hP.1 i).2
      (hWB i) (fun z hz => (hb i j z hz).2.1) (fun z hz => (hb i j z hz).1)
      hG (fun z hz => (hb i j z hz).2.2) (hbi i j) hFm hFi hprojInt
  have hs : HasSum (fun a : Σ i, I i => J a.1 a.2)
      (∫ y in V, F y ∂quadAreaMeasure r) := by
    have ht := hasSum_integral_iUnion (fun a => (hE a).1) hpair hFi.integrableOn
    rw [hUnion] at ht
    convert ht using 1
    funext a
    exact (hE a).2
  have hsum_i (i : ℕ) : (∫ z in W i, quadraticProjection (q (x i) z)
      (pushforwardQD r G V (x i) z)) = ∑' j, J i j := by
    rw [setIntegral_congr_fun (hP.1 i).2 (fun z hz => by rw [hsum i (hWB i hz)])]
    exact integral_quadraticProjection_tsum_branches (measurable_coeff_of_isHolQuadDiff hq (x i))
      (hcm i) (ne_top_of_le_ne_top hrf (hArea' i))
  change (∑' i, ∫ z in W i, quadraticProjection (q (x i) z) (pushforwardQD r G V (x i) z)) = _
  simp only [hsum_i]
  rw [← hs.summable.tsum_sigma' (fun i => hs.summable.comp_injective (i := Sigma.mk i) sigma_mk_injective)]
  exact hs.tsum_eq

/-- The signed projection integral of the actual pushforward equals that of
the source measure along the lifted direction. -/
theorem exists_pushforward_projection_eq_of_measurable_phase {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q)
    {r : Y → ℂ → ℂ} (hr : IsHolQuadDiff r) (hrf : quadDiffNorm r ≠ ⊤)
    {G : Y → X} {V : Set Y} (hV : IsOpen V)
    (hcov : IsCoveringMap (fun y : V => G y))
    (hG : ∀ y ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G y)
    (hPhase : Measurable (liftedQuadraticPhase q r G V)) :
    ∃ (x : ℕ → X) (P : ℕ → Set X), IsChartPartition X x P ∧
      (∑' i, ∫ z in chartAt ℂ (x i) '' P i, quadraticProjection (q (x i) z)
        (pushforwardQD r G V (x i) z)) =
        ∫ y in V, liftedQuadraticPhase q r G V y ∂quadAreaMeasure r := by
  obtain ⟨x, P, R, hP, hR, hD, hPU⟩ := exists_buffered_projection_partition (X := X)
  exact ⟨x, P, hP, pushforward_projection_eq_of_buffered_partition hq hr hrf hV hcov hG hPhase
    x P R hP hR hD hPU⟩

/-- The signed-projection formula when the lifted reference
coefficient is nonzero on the covering domain. -/
theorem exists_pushforward_projection_eq {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q)
    {r : Y → ℂ → ℂ} (hr : IsHolQuadDiff r) (hrf : quadDiffNorm r ≠ ⊤)
    {G : Y → X} {V : Set Y} (hV : IsOpen V)
    (hcov : IsCoveringMap (fun y : V => G y))
    (hG : ∀ y ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G y)
    (hQne : ∀ y ∈ V, liftQD q G y (chartAt ℂ y y) ≠ 0) :
    ∃ (x : ℕ → X) (P : ℕ → Set X), IsChartPartition X x P ∧
      (∑' i, ∫ z in chartAt ℂ (x i) '' P i, quadraticProjection (q (x i) z)
        (pushforwardQD r G V (x i) z)) =
        ∫ y in V, liftedQuadraticPhase q r G V y ∂quadAreaMeasure r :=
  exists_pushforward_projection_eq_of_measurable_phase hq hr hrf hV hcov hG
    (measurable_liftedQuadraticPhase hq hr hV hG hQne)

end Thurston
