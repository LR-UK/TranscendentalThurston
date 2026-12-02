module

public import Thurston.Analysis.BranchIntrinsicArea
public import Thurston.Analysis.PushforwardLocal
public import Thurston.Analysis.OneSheet
public import Thurston.Analysis.FibreMultiplicity
public import Thurston.Analysis.BranchNormal

@[expose] public section

/-! # Definite mass on one actual sheet of a buffered coordinate disc -/

open Set Function Filter Topology Metric MeasureTheory LiZhongQC
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

variable {Y X : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
  [SecondCountableTopology Y] [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y]
  [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

set_option maxHeartbeats 800000 in
/-- If the compact region contributes positive mass over the inner disc
and meets each fibre in at most N points, one actual holomorphic inverse
branch has definite mass on the middle disc. -/
theorem exists_branch_with_definite_quadArea_on_buffered_chart
    {r : Y → ℂ → ℂ} (hr : IsHolQuadDiff r) (hrf : quadDiffNorm r ≠ ⊤)
    {G : Y → X} {V : Set Y} (hV : IsOpen V)
    (hcov : IsCoveringMap (fun y : V => G y))
    (hG : ∀ y ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G y)
    {K : Set Y} (hK : MeasurableSet K) (hKV : K ⊆ V)
    {N : ℕ} (hN : 0 < N)
    (hcount : ∀ x, (K ∩ G ⁻¹' {x}).Finite ∧ (K ∩ G ⁻¹' {x}).ncard ≤ N)
    {z₀ : ℂ} {R₀ R₁ R₂ : ℝ} (h₀ : 0 < R₀) (h₁ : R₀ < R₁) (h₂ : R₁ < R₂)
    {e : ℂ → X} (he : ∀ z ∈ ball z₀ R₂, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e z)
    (hei : InjOn e (ball z₀ R₂)) {a : ℝ} (ha : 0 < a)
    (hmass : a ≤ (quadAreaMeasure r).real
      (K ∩ G ⁻¹' (e '' ball z₀ R₀))) :
    let C := (Real.pi * ((R₁ - R₀) / 2) ^ 2)⁻¹
    ∃ b : ℂ → Y, MapsTo b (ball z₀ R₂) V ∧ InjOn b (ball z₀ R₂) ∧
      (∀ z ∈ ball z₀ R₂, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) b z) ∧
      EqOn (G ∘ b) e (ball z₀ R₂) ∧
      a / (2 * N * C * volume.real (ball z₀ R₀)) ≤
        (quadAreaMeasure r).real (b '' ball z₀ R₁) := by
  classical
  intro C
  let D := ball z₀ R₂
  let U := ball z₀ R₁
  let W := ball z₀ R₀
  let μ := quadAreaMeasure r
  let ν := volume.restrict W
  have hWD : W ⊆ D := ball_subset_ball (h₁.le.trans h₂.le)
  have hUD : U ⊆ D := ball_subset_ball h₂.le
  let I := (fun y : V => G y) ⁻¹' {(e z₀)}
  haveI : Countable I := hcov.countable_fibre _
  have hR : 0 < R₂ := h₀.trans (h₁.trans h₂)
  let a₀ : D := ⟨z₀, mem_ball_self hR⟩
  letI : ContractibleSpace D := (convex_ball z₀ R₂).contractibleSpace ⟨z₀, a₀.2⟩
  letI : SimplyConnectedSpace D := SimplyConnectedSpace.ofContractible D
  obtain ⟨b, hbAll, hdisj, hUnion⟩ :=
    exists_holomorphic_inverse_branches hV hcov hG isOpen_ball he hei a₀
  have hb (i : I) := (hbAll i).1
  have hbi (i : I) := (hbAll i).2
  let Q (i : I) (z : ℂ) := pbQD r (b i) z z
  let T (i : I) := W ∩ b i ⁻¹' K
  let g (i : I) := (T i).indicator fun z => ‖Q i z‖
  let F (z : ℂ) := ∑' i, g i z
  have hQ (i : I) : DifferentiableOn ℂ (Q i) D :=
    differentiableOn_pbQD_diagonal hr isOpen_ball (fun z hz => (hb i z hz).2.1)
  have hT (i : I) : MeasurableSet (T i) := by
    let b' := D.piecewise (b i) (fun _ => b i 0)
    have hbC : ContinuousOn (b i) D := fun z hz => (hb i z hz).2.1.continuousAt.continuousWithinAt
    have hb'M : Measurable b' := hbC.measurable_piecewise continuousOn_const measurableSet_ball
    have he : T i = W ∩ b' ⁻¹' K := by
      ext z
      have heq (hz : z ∈ W) : b' z = b i z := piecewise_eq_of_mem _ _ _ (hWD hz)
      constructor
      · rintro ⟨hz, hzK⟩
        refine ⟨hz, ?_⟩
        change b' z ∈ K
        rwa [heq hz]
      · rintro ⟨hz, hzK⟩
        refine ⟨hz, ?_⟩
        change b' z ∈ K at hzK
        rwa [heq hz] at hzK
    rw [he]
    exact measurableSet_ball.inter (hb'M hK)
  have hAreaU := tsum_lintegral_pbQD_le_quadDiffNorm_on hr b (U := fun _ => D) (W := fun _ => U)
    (fun _ => isOpen_ball) (fun _ => measurableSet_ball) (fun _ => hUD)
    (fun i z hz => (hb i z hz).2.1) hbi
    (fun _ _ hij => (hdisj hij).mono (image_mono hUD) (image_mono hUD))
  have hAreaW := tsum_lintegral_pbQD_le_quadDiffNorm_on hr b (U := fun _ => D) (W := fun _ => W)
    (fun _ => isOpen_ball) (fun _ => measurableSet_ball) (fun _ => hWD)
    (fun i z hz => (hb i z hz).2.1) hbi
    (fun _ _ hij => (hdisj hij).mono (image_mono hWD) (image_mono hWD))
  have hgm (i : I) : AEStronglyMeasurable (g i) ν :=
    (((hQ i).continuousOn.mono hWD).aestronglyMeasurable measurableSet_ball).norm.indicator (hT i)
  have hgf : (∑' i, ∫⁻ z, ‖g i z‖ₑ ∂ν) ≠ ⊤ := by
    refine ne_top_of_le_ne_top hrf ((ENNReal.tsum_le_tsum fun i => lintegral_mono fun z => ?_).trans hAreaW)
    simp only [← ofReal_norm]
    by_cases hz : z ∈ T i
    · simp [g, hz, Q]
    · simp [g, hz]
  have hFi : Integrable F ν := by
    refine ⟨(AEMeasurable.tsum (fun i => (hgm i).aemeasurable)).aestronglyMeasurable,
      hasFiniteIntegral_iff_eNorm.2 ?_⟩
    calc (∫⁻ z, ‖F z‖ₑ ∂ν) ≤ ∫⁻ z, ∑' i, ‖g i z‖ₑ ∂ν :=
          lintegral_mono fun _ => eNorm_tsum_le_tsum_eNorm
      _ = ∑' i, ∫⁻ z, ‖g i z‖ₑ ∂ν := lintegral_tsum (fun i => (hgm i).eNorm)
      _ < ⊤ := hgf.lt_top
  have hUfi (i : I) : Integrable (Q i) (volume.restrict U) := by
    refine ⟨((hQ i).continuousOn.mono hUD).aestronglyMeasurable measurableSet_ball,
      hasFiniteIntegral_iff_eNorm.2 ?_⟩
    refine (le_tsum (fun i => ∫⁻ z in U, ‖Q i z‖ₑ) i).trans_lt ?_
    exact (by simpa only [Q, ofReal_norm] using hAreaU.trans_lt hrf.lt_top)
  let A (i : I) := b i '' T i
  have hAi (i : I) : MeasurableSet (A i) ∧
      μ (A i) = ∫⁻ z in T i, ENNReal.ofReal ‖Q i z‖ :=
    quadAreaMeasure_image_eq_lintegral_pbQD hr isOpen_ball (fun z hz => (hb i z hz).2.1)
      (hbi i) (hT i) (inter_subset_left.trans hWD)
  have hdA : Pairwise (Disjoint on A) := fun i j hij =>
    (hdisj hij).mono (image_mono (inter_subset_left.trans hWD)) (image_mono (inter_subset_left.trans hWD))
  have hUA : (⋃ i, A i) = K ∩ G ⁻¹' (e '' W) := by
    ext y
    constructor
    · rintro hy
      obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hy
      exact ⟨hz.2, z, hz.1, (hb i z (hWD hz.1)).2.2.symm⟩
    · rintro ⟨hy, z, hz, he⟩
      have hx : y ∈ V ∩ G ⁻¹' (e '' D) := ⟨hKV hy, z, hWD hz, he⟩
      rw [← hUnion] at hx
      obtain ⟨i, w, hw, hw'⟩ := mem_iUnion.1 hx
      have hwz : w = z := hei hw (hWD hz)
        (((hb i w hw).2.2).symm.trans ((congrArg G hw').trans he.symm))
      have hzK : b i z ∈ K := by rw [← hwz, hw']; exact hy
      exact mem_iUnion.2 ⟨i, z, ⟨hz, hzK⟩, hwz ▸ hw'⟩
  letI : IsFiniteMeasure μ := ⟨by change quadAreaMeasure r univ < ⊤; rw [quadAreaMeasure_univ hr]; exact hrf.lt_top⟩
  have hmassF : a ≤ ∫ z, F z ∂ν := by
    have he : (∫ z, F z ∂ν) = μ.real (⋃ i, A i) := by
      rw [show (∫ z, F z ∂ν) = ∑' i, ∫ z, g i z ∂ν from integral_tsum hgm hgf,
        measureReal_def, measure_iUnion hdA (fun i => (hAi i).1),
        ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _)]
      refine tsum_congr fun i => ?_
      rw [(hAi i).2]
      dsimp only [g, ν]
      rw [integral_indicator (hT i), Measure.restrict_restrict (hT i), inter_eq_left.2 inter_subset_left]
      simpa only [ofReal_norm] using integral_norm_eq_lintegral_eNorm
        (((hQ i).continuousOn.mono (inter_subset_left.trans hWD)).aestronglyMeasurable (hT i))
    rwa [he, hUA]
  have hpoint (z : ℂ) (hz : z ∈ W) :
      ∃ S : Finset I, S.card ≤ N ∧ F z ≤ ∑ i ∈ S, |‖Q i z‖| := by
    let J : Set I := {i | b i z ∈ K}
    have hmap : MapsTo (fun i : I => b i z) J (K ∩ G ⁻¹' {(e z)}) :=
      fun i hi => ⟨hi, (hb i z (hWD hz)).2.2⟩
    have hbj : Injective (fun i : I => b i z) := by
      intro i j he
      by_contra hij
      exact Set.disjoint_left.1 (hdisj hij) (mem_image_of_mem _ (hWD hz)) ⟨z, hWD hz, he.symm⟩
    obtain ⟨hFin, hCard⟩ := hcount (e z)
    have hJ : J.Finite := Finite.of_finite_image (hFin.subset (image_subset_iff.2 hmap)) hbj.injOn
    refine ⟨hJ.toFinset, ?_, ?_⟩
    · rw [← ncard_eq_toFinset_card _ hJ]
      exact (ncard_le_ncard_of_injOn (fun i : I => b i z) hmap hbj.injOn hFin).trans hCard
    · change (∑' i, g i z) ≤ _
      rw [tsum_eq_sum]
      · apply Finset.sum_le_sum
        intro i hi
        have hiJ : i ∈ J := hJ.mem_toFinset.1 hi
        have hiT : z ∈ T i := ⟨hz, hiJ⟩
        change (T i).indicator (fun w => ‖Q i w‖) z ≤ _
        rw [indicator_of_mem hiT, abs_of_nonneg (norm_nonneg _)]
      · intro i hi
        have hn : z ∉ T i := fun h => hi (hJ.mem_toFinset.2 h.2)
        exact indicator_of_notMem hn _
  let d := (R₁ - R₀) / 2
  have hd : 0 < d := half_pos (sub_pos.2 h₁)
  have hC : 0 < C := by dsimp [C]; positivity
  let m (i : I) := ∫ z in U, ‖Q i z‖
  have hmean (i : I) (z : ℂ) (hz : z ∈ W) : |‖Q i z‖| ≤ C * m i := by
    have hsmall : closedBall z d ⊆ U := by
      intro w hw
      have h := dist_triangle w z z₀
      have h₁' := mem_closedBall.1 hw
      have h₀' := mem_ball.1 hz
      apply mem_ball.2
      dsimp [d] at h₁'
      linarith
    have hv : volume.real (ball z d) = Real.pi * d ^ 2 := by
      rw [measureReal_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal hd.le, ENNReal.coe_toReal, NNReal.coe_real_pi]
      exact mul_comm _ _
    have hm := norm_le_setAverage_norm_ball hd (fun w hw => (hQ i).analyticOnNhd isOpen_ball w (hUD (hsmall hw)))
    rw [setAverage_eq, smul_eq_mul, hv] at hm
    rw [abs_of_nonneg (norm_nonneg _)]
    exact hm.trans (mul_le_mul_of_nonneg_left
      (setIntegral_mono_set (hUfi i).norm (Eventually.of_forall fun _ => norm_nonneg _)
        (Eventually.of_forall fun _ h => hsmall (ball_subset_closedBall h))) hC.le)
  obtain ⟨i, him⟩ := exists_branch_mass_ge (μ := volume) measurableSet_ball measure_ball_lt_top.ne
    (ENNReal.toReal_pos (measure_ball_pos volume z₀ h₀).ne' measure_ball_lt_top.ne)
    hC hmean hFi ha hmassF hN hpoint
  have hmassEq : μ.real (b i '' U) = m i := by
    rw [measureReal_def, (quadAreaMeasure_image_eq_lintegral_pbQD hr isOpen_ball
      (fun z hz => (hb i z hz).2.1) (hbi i) measurableSet_ball hUD).2]
    simpa only [Q, ofReal_norm] using (integral_norm_eq_lintegral_eNorm (hUfi i).aestronglyMeasurable).symm
  exact ⟨b i, fun z hz => (hb i z hz).1, hbi i, fun z hz => (hb i z hz).2.1, fun z hz => (hb i z hz).2.2,
    hmassEq.symm ▸ him⟩


/-- The preferred chart ball is a special case of a buffered
holomorphic target parametrisation. -/
theorem exists_branch_with_definite_quadArea_on_buffered_disc
    {r : Y → ℂ → ℂ} (hr : IsHolQuadDiff r) (hrf : quadDiffNorm r ≠ ⊤)
    {G : Y → X} {V : Set Y} (hV : IsOpen V)
    (hcov : IsCoveringMap (fun y : V => G y))
    (hG : ∀ y ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G y)
    {K : Set Y} (hK : MeasurableSet K) (hKV : K ⊆ V)
    {N : ℕ} (hN : 0 < N)
    (hcount : ∀ x, (K ∩ G ⁻¹' {x}).Finite ∧ (K ∩ G ⁻¹' {x}).ncard ≤ N)
    (x : X) {z₀ : ℂ} {R₀ R₁ R₂ : ℝ} (h₀ : 0 < R₀) (h₁ : R₀ < R₁) (h₂ : R₁ < R₂)
    (hchart : ball z₀ R₂ ⊆ (chartAt ℂ x).target) {a : ℝ} (ha : 0 < a)
    (hmass : a ≤ (quadAreaMeasure r).real
      (K ∩ G ⁻¹' ((chartAt ℂ x).symm '' ball z₀ R₀))) :
    let C := (Real.pi * ((R₁ - R₀) / 2) ^ 2)⁻¹
    ∃ b : ℂ → Y, MapsTo b (ball z₀ R₂) V ∧ InjOn b (ball z₀ R₂) ∧
      (∀ z ∈ ball z₀ R₂, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) b z) ∧
      EqOn (G ∘ b) (chartAt ℂ x).symm (ball z₀ R₂) ∧
      a / (2 * N * C * volume.real (ball z₀ R₀)) ≤
        (quadAreaMeasure r).real (b '' ball z₀ R₁) :=
  exists_branch_with_definite_quadArea_on_buffered_chart hr hrf hV hcov hG hK hKV hN hcount
    h₀ h₁ h₂ (fun _ hz => mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ x) (hchart hz))
    ((chartAt ℂ x).symm.injOn.mono hchart) ha hmass

end Thurston
