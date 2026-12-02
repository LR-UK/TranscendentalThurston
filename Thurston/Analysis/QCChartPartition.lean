module

public import Thurston.Analysis.QCAreaTransport
public import Thurston.MS.LocalInverse
public import LiZhongQC.Lemmas.FiniteTypeCover

@[expose] public section

/-! # Compatible chart partitions and quasiconformal transport of area -/

open Set MeasureTheory LiZhongQC
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y]

/-- Chart coordinates of an image piece are the image of its source coordinates
under the two-chart expression for the homeomorphism. -/
theorem chart_image_homeomorph_eq_pairExpr_image (h : X ≃ₜ Y) (x : X) (y : Y)
    {P : Set X} (hx : P ⊆ (chartAt ℂ x).source) :
    chartAt ℂ y '' (h '' P) = MS.pairExpr h x y '' (chartAt ℂ x '' P) := by
  ext z
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨chartAt ℂ x a, mem_image_of_mem _ ha, by
      simp only [MS.pairExpr, Function.comp_apply, (chartAt ℂ x).left_inv (hx ha)]⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨h a, mem_image_of_mem h ha, by
      simp only [MS.pairExpr, Function.comp_apply, (chartAt ℂ x).left_inv (hx ha)]⟩

/-- A piece contained in the two chart sources lies in the natural domain of
the coordinate map. -/
theorem chart_image_subset_pairDomain (h : X ≃ₜ Y) (x : X) (y : Y) {P : Set X}
    (hx : P ⊆ (chartAt ℂ x).source) (hy : P ⊆ h ⁻¹' (chartAt ℂ y).source) :
    chartAt ℂ x '' P ⊆ MS.pairDomain h x y := by
  rintro _ ⟨a, ha, rfl⟩
  refine ⟨(chartAt ℂ x).map_source (hx ha), ?_⟩
  change h ((chartAt ℂ x).symm (chartAt ℂ x a)) ∈ (chartAt ℂ y).source
  rw [(chartAt ℂ x).left_inv (hx ha)]
  exact hy ha

variable [IsManifold 𝓘(ℂ) 1 X] [IsManifold 𝓘(ℂ) 1 Y]
  [SecondCountableTopology X] [Nonempty X]

/-- Take one measurable source partition such that the relative marking also
maps each piece into a single preferred target chart. The image pieces give
the corresponding target partition. -/
theorem exists_qc_chartPartitions {K : ℝ} {h : X ≃ₜ Y} (hh : IsKQuasiconformal K h) :
    ∃ (x : ℕ → X) (P : ℕ → Set X),
      IsChartPartition X x P ∧ IsChartPartition Y (h ∘ x) (fun i => h '' P i) ∧
      ∀ i, chartAt ℂ (x i) '' P i ⊆ MS.pairDomain h (x i) (h (x i)) := by
  let V (x : X) := (chartAt ℂ x).source ∩ h ⁻¹' (chartAt ℂ (h x)).source
  have hVo x : IsOpen (V x) := (chartAt ℂ x).open_source.inter
    ((chartAt ℂ (h x)).open_source.preimage h.continuous)
  have hVx x : x ∈ V x := ⟨mem_chart_source ℂ x, mem_chart_source ℂ (h x)⟩
  obtain ⟨x, P, hP, hPV⟩ := s82cmp_exists_chartPartition V hVo hVx
    (fun _ => inter_subset_left)
  have hy (i : ℕ) : P i ⊆ h ⁻¹' (chartAt ℂ (h (x i))).source :=
    (hPV i).trans inter_subset_right
  have hdom i := chart_image_subset_pairDomain h (x i) (h (x i)) (hP.1 i).1 (hy i)
  refine ⟨x, P, hP, ⟨?_, ?_, ?_⟩, hdom⟩
  · intro i
    have hqc := (MS.isKQuasiconformal_iff_pairExpr.1 hh).2 (x i) (h (x i))
    refine ⟨image_subset_iff.2 (hy i), ?_⟩
    change MeasurableSet (chartAt ℂ (h (x i)) '' (h '' P i))
    rw [chart_image_homeomorph_eq_pairExpr_image h (x i) (h (x i)) (hP.1 i).1]
    exact (hP.1 i).2.image_of_continuousOn_injOn
      (hqc.2.2.1.1.mono (hdom i)) (hqc.2.2.1.2.1.mono (hdom i))
  · intro i j hij
    rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, he⟩
    exact Set.disjoint_left.1 (hP.2.1 hij) ha (h.injective he ▸ hb)
  · rw [← image_iUnion, hP.2.2, image_univ]
    exact Set.eq_univ_of_forall fun y => h.surjective y

/-- For compatible pieces, weighted target area is the source integral of the
coefficient multiplied by the planar Jacobian of the relative marking. -/
theorem lintegral_qc_chartPiece_image {K : ℝ} {h : X ≃ₜ Y} (hh : IsKQuasiconformal K h)
    {x : X} {y : Y} {P : Set X} (hx : P ⊆ (chartAt ℂ x).source)
    (hm : MeasurableSet (chartAt ℂ x '' P))
    (hd : chartAt ℂ x '' P ⊆ MS.pairDomain h x y) (g : ℂ → ℝ≥0∞) :
    ∫⁻ w in chartAt ℂ y '' (h '' P), g w =
      ∫⁻ z in chartAt ℂ x '' P,
        ENNReal.ofReal (jacobian (MS.pairExpr h x y) z) * g (MS.pairExpr h x y z) := by
  rw [chart_image_homeomorph_eq_pairExpr_image h x y hx]
  exact lintegral_image_eq_lintegral_qc_jacobian
    ((MS.isKQuasiconformal_iff_pairExpr.1 hh).2 x y) hm hd g

end Thurston
