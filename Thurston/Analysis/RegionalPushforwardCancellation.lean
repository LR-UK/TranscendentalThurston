module

public import Thurston.Analysis.BranchIntrinsicArea
public import Thurston.Analysis.PushforwardArea

@[expose] public section

/-! # Regional cancellation bounds for the actual quadratic pushforward -/

open Set Function Filter Topology Metric MeasureTheory LiZhongQC
open scoped ENNReal Manifold ContDiff

noncomputable section

namespace Thurston

variable {X Y : Type*}
  [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [SecondCountableTopology X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
  [SecondCountableTopology Y] [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y]

/-- A map continuous on a measurable region is measurable for the
measure restricted to that region, regardless of its values outside. -/
theorem aemeasurable_restrict_of_continuousOn {G : Y → X} {V : Set Y}
    (hV : MeasurableSet V) (hG : ContinuousOn G V) (μ : Measure Y) :
    AEMeasurable G (μ.restrict V) := by
  classical
  let f := V.piecewise G (fun _ => Classical.arbitrary X)
  have hf : Measurable f := hG.measurable_piecewise continuousOn_const hV
  exact hf.aemeasurable.congr ((ae_restrict_mem hV).mono fun y hy =>
    piecewise_eq_of_mem _ _ _ hy)

/-- On every measurable target region, retaining the absolute values before
summing branches gives at least the area of the holomorphic pushforward. -/
theorem quadAreaMeasure_pushforwardQD_le_map {r : Y → ℂ → ℂ} (hr : IsHolQuadDiff r)
    (hrf : quadDiffNorm r ≠ ⊤) {G : Y → X} {V : Set Y} (hV : IsOpen V)
    (hcov : IsCoveringMap (fun y : V => G y))
    (hG : ∀ y ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G y) :
    quadAreaMeasure (pushforwardQD r G V) ≤ Measure.map G ((quadAreaMeasure r).restrict V) := by
  classical
  let μ := quadAreaMeasure r
  let ν := quadAreaMeasure (pushforwardQD r G V)
  let ρ := Measure.map G (μ.restrict V)
  have hGm := aemeasurable_restrict_of_continuousOn hV.measurableSet
    (fun y hy => (hG y hy).continuousAt.continuousWithinAt) μ
  have hν := isHolQuadDiff_pushforwardQD hr hrf hV hcov hG
  have hex (a : X) : ∃ R > 0, ball (chartAt ℂ a a) R ⊆ (chartAt ℂ a).target :=
    Metric.mem_nhds_iff.1 ((chartAt ℂ a).open_target.mem_nhds
      ((chartAt ℂ a).map_source (mem_chart_source ℂ a)))
  choose R hR hD using hex
  let U (a : X) := (chartAt ℂ a).source ∩ chartAt ℂ a ⁻¹' ball (chartAt ℂ a a) (R a)
  obtain ⟨x, P, hP, hPU⟩ := s82cmp_exists_chartPartition U
    (fun a => (chartAt ℂ a).isOpen_inter_preimage isOpen_ball)
    (fun a => ⟨mem_chart_source ℂ a, mem_ball_self (hR a)⟩) (fun _ => inter_subset_left)
  let I (i : ℕ) := (fun y : V => G y) ⁻¹' {((chartAt ℂ (x i)).symm (chartAt ℂ (x i) (x i)))}
  let D (i : ℕ) := ball (chartAt ℂ (x i) (x i)) (R (x i))
  haveI (i : ℕ) : Countable (I i) := hcov.countable_fibre _
  choose b hb hbi hd hcover hsum using fun i =>
    exists_pushforwardQD_eq_tsum_pbQD_on_ball (q := r) hV hcov hG (x i) (hR (x i)) (hD (x i))
  refine Measure.le_iff.2 fun W hW => ?_
  let S (i : ℕ) := P i ∩ W
  have hS (i : ℕ) : MeasurableSet (S i) :=
    (measurableSet_of_measurable_chartImage (x i) (hP.1 i).1 (hP.1 i).2).inter hW
  have hSd : Pairwise (Disjoint on S) := fun i j hij =>
    (hP.2.1 hij).mono inter_subset_left inter_subset_left
  have hSW : (⋃ i, S i) = W := by simp [S, ← iUnion_inter, hP.2.2]
  change ν W ≤ ρ W
  rw [← hSW, measure_iUnion hSd hS, measure_iUnion hSd hS]
  apply tsum_le_tsum
  intro i
  change ν (S i) ≤ ρ (S i)
  let B := chartAt ℂ (x i) '' S i
  have hB : MeasurableSet B := measurableSet_chartPiece_inter hP hW i
  have hBD : B ⊆ D i := by
    rintro _ ⟨w, hw, rfl⟩
    exact (hPU i hw.1).2
  have hbd (j : I i) : MeasurableSet (b i j '' B) ∧
      μ (b i j '' B) = ∫⁻ z in B, ‖pbQD r (b i j) z z‖ₑ := by
    simpa only [ofReal_norm] using quadAreaMeasure_image_eq_lintegral_pbQD hr isOpen_ball
      (fun z hz => (hb i j z hz).2.1) (hbi i j) hB hBD
  have hpair : Pairwise (Disjoint on fun j : I i => b i j '' B) :=
    fun _ _ hij => (hd i hij).mono (image_mono hBD) (image_mono hBD)
  have hinc : (⋃ j : I i, b i j '' B) ⊆ G ⁻¹' S i ∩ V := by
    rintro _ hy
    obtain ⟨j, z, ⟨w, hw, rfl⟩, rfl⟩ := mem_iUnion.1 hy
    have hzB : chartAt ℂ (x i) w ∈ B := mem_image_of_mem _ hw
    have hh := hb i j _ (hBD hzB)
    refine ⟨?_, hh.1⟩
    change G (b i j (chartAt ℂ (x i) w)) ∈ S i
    rwa [hh.2.2, (chartAt ℂ (x i)).left_inv ((hP.1 i).1 hw.1)]
  rw [show ν (S i) = ∫⁻ z in B, ‖pushforwardQD r G V (x i) z‖ₑ by
    simpa only [ofReal_norm] using quadAreaMeasure_apply_of_subset_chart hν
      (x i) (hS i) (inter_subset_left.trans (hP.1 i).1)]
  rw [show ρ (S i) = μ (G ⁻¹' S i ∩ V) by
    rw [Measure.map_apply_of_aemeasurable hGm (hS i), Measure.restrict_apply' hV.measurableSet]]
  calc (∫⁻ z in B, ‖pushforwardQD r G V (x i) z‖ₑ)
      ≤ ∫⁻ z in B, ∑' j : I i, ‖pbQD r (b i j) z z‖ₑ := by
        apply setLIntegral_mono' hB
        intro z hz
        rw [hsum i (hBD hz)]
        exact eNorm_tsum_le_tsum_eNorm
    _ = ∑' j : I i, μ (b i j '' B) := by
      rw [lintegral_tsum]
      · exact tsum_congr fun j => (hbd j).2.symm
      · intro j
        have hj := differentiableOn_pbQD_diagonal hr isOpen_ball (fun z hz => (hb i j z hz).2.1)
        exact ((hj.continuousOn.mono hBD).aestronglyMeasurable hB).eNorm
    _ = μ (⋃ j : I i, b i j '' B) := (measure_iUnion hpair fun j => (hbd j).1).symm
    _ ≤ μ (G ⁻¹' S i ∩ V) := measure_mono hinc

/-- An approximating region on one sheet keeps its mass at the next
level up to the total contraction loss. This bound can be iterated along
the chain of chosen sheets. -/
theorem quadAreaMeasure_real_region_le_pushforward_add_total_loss
    {r : Y → ℂ → ℂ} (hr : IsHolQuadDiff r) (hrf : quadDiffNorm r ≠ ⊤)
    {G : Y → X} {V : Set Y} (hV : IsOpen V)
    (hcov : IsCoveringMap (fun y : V => G y))
    (hG : ∀ y ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G y)
    {A : Set Y} {W : Set X} (hW : MeasurableSet W) (hA : A ⊆ G ⁻¹' W ∩ V) :
    (quadAreaMeasure r).real A ≤ (quadAreaMeasure (pushforwardQD r G V)).real W +
      ((quadDiffNorm r).toReal - (quadDiffNorm (pushforwardQD r G V)).toReal) := by
  let μ := quadAreaMeasure r
  let ν := quadAreaMeasure (pushforwardQD r G V)
  let ρ := Measure.map G (μ.restrict V)
  have hν := isHolQuadDiff_pushforwardQD hr hrf hV hcov hG
  have hμf : μ univ < ⊤ := (quadAreaMeasure_univ hr).symm ▸ hrf.lt_top
  letI : IsFiniteMeasure μ := ⟨hμf⟩
  letI : IsFiniteMeasure ρ := (μ.restrict V).isFiniteMeasure_map _
  have hνf : ν univ < ⊤ := by
    rw [show ν univ = quadDiffNorm (pushforwardQD r G V) from quadAreaMeasure_univ hν]
    exact (quadDiffNorm_pushforwardQD_le hr hrf hV hcov hG).trans_lt hrf.lt_top
  letI : IsFiniteMeasure ν := ⟨hνf⟩
  have hGm := aemeasurable_restrict_of_continuousOn hV.measurableSet
    (fun y hy => (hG y hy).continuousAt.continuousWithinAt) μ
  have hρ (B : Set X) (hB : MeasurableSet B) : ρ B = μ (G ⁻¹' B ∩ V) := by
    rw [Measure.map_apply_of_aemeasurable hGm hB, Measure.restrict_apply' hV.measurableSet]
  have h₁ : μ.real A ≤ ρ.real W := by
    change (μ A).toReal ≤ (ρ W).toReal
    rw [hρ W hW]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hA)
  have h₂ : ρ.real univ ≤ μ.real univ := by
    change (ρ univ).toReal ≤ (μ univ).toReal
    rw [hρ univ MeasurableSet.univ]
    exact ENNReal.toReal_mono hμf.ne (measure_mono (subset_univ _))
  have h₃ : ν.real Wᶜ ≤ ρ.real Wᶜ :=
    ENNReal.toReal_mono (measure_ne_top _ _) (quadAreaMeasure_pushforwardQD_le_map hr hrf hV hcov hG _)
  rw [measureReal_compl hW, measureReal_compl hW] at h₃
  change μ.real A ≤ ν.real W + ((quadDiffNorm r).toReal -
    (quadDiffNorm (pushforwardQD r G V)).toReal)
  rw [← quadAreaMeasure_univ hr, ← quadAreaMeasure_univ hν]
  change μ.real A ≤ ν.real W + (μ.real univ - ν.real univ)
  linarith

end Thurston
