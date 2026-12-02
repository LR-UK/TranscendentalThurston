module

public import Thurston.Analysis.BranchProjectionMeasure
public import Thurston.Analysis.QCChartPartition
public import LiZhongQC.Ch07.S26_TeichmullerUniqueness

@[expose] public section

/-! # Exact transport of flat area under Teichmüller maps -/

open Set Filter Topology MeasureTheory Function LiZhongQC
open scoped Manifold ContDiff ENNReal
noncomputable section

namespace Thurston

variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
  [SecondCountableTopology X] [Nonempty X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [SecondCountableTopology Y] [Nonempty Y] [ChartedSpace ℂ Y]
  [IsManifold 𝓘(ℂ) ω Y] [MeasurableSpace Y] [BorelSpace Y]

/-- The exact stretch multiplies the flat area of every measurable
region by its dilatation, as an equality of measures on the source. -/
theorem map_quadAreaMeasure_symm_teichmuller
    {f : X ≃ₜ Y} {q : X → ℂ → ℂ} {r : Y → ℂ → ℂ} {k : ℝ}
    (h : IsTeichmullerMap f q r k) :
    Measure.map f.symm (quadAreaMeasure r) =
      ENNReal.ofReal ((1 + k) / (1 - k)) • quadAreaMeasure q := by
  let K := ENNReal.ofReal ((1 + k) / (1 - k))
  obtain ⟨K₀, hK₀⟩ := h.qc
  obtain ⟨x, P, hP, hQ, -⟩ := exists_qc_chartPartitions (show IsKQuasiconformal K₀ f from hK₀)
  ext W hW
  have hWim : f.symm ⁻¹' W = f '' W := by
    ext y
    constructor
    · exact fun hy => ⟨f.symm y, hy, f.apply_symm_apply y⟩
    · rintro ⟨z, hz, rfl⟩
      change f.symm (f z) ∈ W
      rwa [f.symm_apply_apply]
  rw [Measure.map_apply f.symm.continuous.measurable hW, hWim]
  let S (i : ℕ) := P i ∩ W
  have hSm (i : ℕ) : MeasurableSet (S i) :=
    (measurableSet_of_measurable_chartImage (x i) (hP.1 i).1 (hP.1 i).2).inter hW
  have hTm (i : ℕ) : MeasurableSet (f '' S i) := f.measurableEmbedding.measurableSet_image.2 (hSm i)
  have hSdisj : Pairwise (Disjoint on S) := fun _ _ hij => (hP.2.1 hij).mono inter_subset_left inter_subset_left
  have hTdisj : Pairwise (Disjoint on fun i => f '' S i) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, he⟩
    exact Set.disjoint_left.1 (hSdisj hij) ha (f.injective he ▸ hb)
  have hSu : (⋃ i, S i) = W := by rw [← iUnion_inter, hP.2.2, univ_inter]
  have hTu : (⋃ i, f '' S i) = f '' W := by rw [← image_iUnion, hSu]
  rw [← hTu, measure_iUnion hTdisj hTm, smul_apply, smul_eq_mul,
    ← hSu, measure_iUnion hSdisj hSm, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro i
  have hSsub : S i ⊆ (chartAt ℂ (x i)).source := inter_subset_left.trans (hP.1 i).1
  have hTsub : f '' S i ⊆ (chartAt ℂ (f (x i))).source :=
    (image_mono inter_subset_left).trans (hQ.1 i).1
  rw [quadAreaMeasure_apply_of_subset_chart h.terminal _ (hTm i) hTsub,
    quadAreaMeasure_apply_of_subset_chart h.initial _ (hSm i) hSsub,
    s26w_teich_piece h _ _ _ hSsub hTsub (measurableSet_chartPiece_inter hP hW i)]
  exact lintegral_const_mul' K _ ENNReal.ofReal_ne_top

end Thurston
