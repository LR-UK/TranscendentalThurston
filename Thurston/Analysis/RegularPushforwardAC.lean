module

public import Thurston.Analysis.BranchIntrinsicArea
public import Thurston.Analysis.PushforwardLocal
public import Thurston.Cylinder.CaseERay

@[expose] public section

/-! # Absolute continuity of the transported positive area on the regular base -/

open Set Function Filter Topology Metric MeasureTheory LiZhongQC
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

variable {Y X : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
  [SecondCountableTopology Y] [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y]
  [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [SecondCountableTopology X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]

/-- Pushing the positive quadratic area on the regular inverse images
gives an absolutely continuous measure relative to the target flat area.
The points over zeros are excluded by the regular-domain restriction. -/
theorem map_restrict_quadAreaMeasure_absolutelyContinuous
    {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q) {r : Y → ℂ → ℂ} (hr : IsHolQuadDiff r)
    {G : Y → X} {D : Set Y} (hD : IsOpen D) (hcov : IsCoveringMap (fun y : D => G y))
    (hG : ∀ y ∈ D, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G y) :
    let V := D ∩ G ⁻¹' {x | IsRegularPoint q x}
    Measure.map G ((quadAreaMeasure r).restrict V) ≪ quadAreaMeasure q := by
  classical
  intro V
  let Z : Set X := {x | IsRegularPoint q x}
  have hZ : IsOpen Z := isOpen_regularPoint hq
  have hGc : ContinuousOn G D := fun y hy => (hG y hy).continuousAt.continuousWithinAt
  have hV : IsOpen V := hGc.isOpen_inter_preimage hD hZ
  let μ := quadAreaMeasure r
  let ν := quadAreaMeasure q
  let F := V.piecewise G (fun _ => Classical.arbitrary X)
  have hF : Measurable F :=
    (hGc.mono inter_subset_left).measurable_piecewise continuousOn_const hV.measurableSet
  have hGm : AEMeasurable G (μ.restrict V) := hF.aemeasurable.congr (by
    filter_upwards [ae_restrict_mem hV.measurableSet] with y hy
    exact piecewise_eq_of_mem _ _ _ hy)
  suffices h : ∀ W : Set X, MeasurableSet W → ν W = 0 →
      Measure.map G (μ.restrict V) W = 0 by
    intro W hW
    exact measure_mono_null (subset_toMeasurable ν W)
      (h _ (measurableSet_toMeasurable ν W) (by rwa [measure_toMeasurable]))
  intro W hW hnull
  let W' := W ∩ Z
  have hW' : MeasurableSet W' := hW.inter hZ.measurableSet
  have hW₀ : ν W' = 0 := measure_mono_null inter_subset_left hnull
  rw [Measure.map_apply_of_aemeasurable hGm hW, Measure.restrict_apply' hV.measurableSet]
  have hEq : G ⁻¹' W ∩ V = D ∩ G ⁻¹' W' := by
    ext y
    simp only [V, W', mem_inter_iff, mem_preimage]
    tauto
  rw [hEq]
  have hex (a : X) : ∃ R > 0, ball (chartAt ℂ a a) R ⊆ (chartAt ℂ a).target :=
    Metric.mem_nhds_iff.1 ((chartAt ℂ a).open_target.mem_nhds ((chartAt ℂ a).map_source (mem_chart_source ℂ a)))
  choose R hR hB using hex
  let U (a : X) := (chartAt ℂ a).source ∩ chartAt ℂ a ⁻¹' ball (chartAt ℂ a a) (R a)
  obtain ⟨x, P, hP, hPU⟩ := s82cmp_exists_chartPartition U
    (fun a => (chartAt ℂ a).isOpen_inter_preimage isOpen_ball)
    (fun a => ⟨mem_chart_source ℂ a, mem_ball_self (hR a)⟩) (fun _ => inter_subset_left)
  let I (i : ℕ) := (fun y : D => G y) ⁻¹' {((chartAt ℂ (x i)).symm (chartAt ℂ (x i) (x i)))}
  let B (i : ℕ) := ball (chartAt ℂ (x i) (x i)) (R (x i))
  let S (i : ℕ) := chartAt ℂ (x i) '' (P i ∩ W')
  have hS i : MeasurableSet (S i) := measurableSet_chartPiece_inter hP hW' i
  have hSB i : S i ⊆ B i := by
    rintro _ ⟨y, hy, rfl⟩
    exact (hPU i hy.1).2
  have hS₀ i : volume (S i) = 0 :=
    volume_chart_image_eq_zero_of_quadAreaMeasure_eq_zero hq (x i)
      ((measurableSet_of_measurable_chartImage (x i) (hP.1 i).1 (hP.1 i).2).inter hW')
      (inter_subset_left.trans (hP.1 i).1) (hS i) (fun _ hy => hy.2.2)
      (measure_mono_null inter_subset_right hW₀)
  haveI (i : ℕ) : Countable (I i) := hcov.countable_fibre _
  choose b hb hbi hd hU' hsum using fun i =>
    exists_pushforwardQD_eq_tsum_pbQD_on_ball (q := r) hD hcov hG (x i) (hR (x i)) (hB (x i))
  let E (s : Σ i, I i) := b s.1 s.2 '' S s.1
  have hE₀ (s : Σ i, I i) : μ (E s) = 0 := by
    obtain ⟨i, j⟩ := s
    have ht := (quadAreaMeasure_image_eq_lintegral_pbQD hr isOpen_ball
      (fun z hz => (hb i j z hz).2.1) (hbi i j) (hS i) (hSB i)).2
    change μ (b i j '' S i) = 0
    rw [ht, Measure.restrict_eq_zero.2 (hS₀ i), lintegral_zero_measure]
  have hsub : D ∩ G ⁻¹' W' ⊆ ⋃ s, E s := by
    intro y hy
    have hg : G y ∈ ⋃ i, P i := hP.2.2.symm ▸ mem_univ _
    obtain ⟨i, hi⟩ := mem_iUnion.1 hg
    let e := chartAt ℂ (x i)
    let z := e (G y)
    have hz : z ∈ S i := mem_image_of_mem _ ⟨hi, hy.2⟩
    have he : e.symm z = G y := e.left_inv ((hP.1 i).1 hi)
    have yy : y ∈ D ∩ G ⁻¹' ((chartAt ℂ (x i)).symm '' B i) := ⟨hy.1, z, hSB i hz, he⟩
    rw [← hU' i] at yy
    obtain ⟨j, w, hw, hwy⟩ := mem_iUnion.1 yy
    have heq : e.symm w = e.symm z := ((hb i j w hw).2.2).symm.trans ((congrArg G hwy).trans he.symm)
    have hwz : w = z := e.symm.injOn (hB (x i) hw) (hB (x i) (hSB i hz)) heq
    exact mem_iUnion.2 ⟨⟨i, j⟩, z, hz, hwz ▸ hwy⟩
  exact measure_mono_null hsub (measure_iUnion_null hE₀)

end Thurston
