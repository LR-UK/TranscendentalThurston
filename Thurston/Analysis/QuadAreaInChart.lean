module

public import Thurston.Analysis.QuadAreaMeasure
public import Thurston.Teichmuller.PullbackArea

@[expose] public section

/-! # Computing intrinsic quadratic area in a single chart on a measurable set -/

open Set Function MeasureTheory LiZhongQC
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [Nonempty X]

/-- The intrinsic positive area is the coefficient integral in any single
chart containing the measurable region. -/
theorem quadAreaMeasure_apply_of_subset_chart {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q)
    (x : X) {W : Set X} (hW : MeasurableSet W) (hWx : W ⊆ (chartAt ℂ x).source) :
    quadAreaMeasure q W = ∫⁻ z in chartAt ℂ x '' W, ENNReal.ofReal ‖q x z‖ := by
  obtain ⟨p, P, hP, -⟩ := s82cmp_exists_chartPartition (fun x : X => (chartAt ℂ x).source)
    (fun x => (chartAt ℂ x).open_source) (fun x => mem_chart_source ℂ x) (fun _ => subset_rfl)
  rw [quadAreaMeasure_eq_chartDensityMeasure hq hP, chartDensityMeasure_transverse_id_apply hq hP hW]
  have hm (i : ℕ) : MeasurableSet (chartAt ℂ x '' (P i ∩ W)) :=
    measurableSet_chart_image_of (inter_subset_left.trans (hP.1 i).1)
      (inter_subset_right.trans hWx) (measurableSet_chartPiece_inter hP hW i)
  have hU : chartAt ℂ x '' W = ⋃ i, chartAt ℂ x '' (P i ∩ W) := by
    rw [← image_iUnion, ← iUnion_inter, hP.2.2, univ_inter]
  have hd : Pairwise (Disjoint on fun i => chartAt ℂ x '' (P i ∩ W)) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, he⟩
    have hba := (chartAt ℂ x).injOn (hWx hb.2) (hWx ha.2) he
    exact Set.disjoint_left.1 (hP.2.1 hij) ha.1 (hba ▸ hb.1)
  rw [hU, lintegral_iUnion hm hd]
  refine tsum_congr fun i => ?_
  have he := s26v_a_lintegral_chart_change hq (fun _ => 1) (p i) x
    (inter_subset_left.trans (hP.1 i).1) (inter_subset_right.trans hWx)
    (measurableSet_chartPiece_inter hP hW i)
  simpa only [one_mul] using he.symm

end Thurston
