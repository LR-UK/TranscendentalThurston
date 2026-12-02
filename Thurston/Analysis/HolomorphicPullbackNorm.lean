module

public import Thurston.Cylinder.LiftQDHol
public import Thurston.Analysis.BranchProjectionTransport
public import Thurston.Analysis.MeasurableBranchArea
public import LiZhongQC.Lemmas.FiniteTypeCover

@[expose] public section

/-! # Finite area under injective holomorphic pullback -/

open Set Filter Function Topology MeasureTheory LiZhongQC
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Thurston

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- In a preferred source coordinate, pulling back the differential
along the chart inverse of the injective map gives its lifted coefficient. -/
theorem liftQDHol_eq_pbQD_chart_symm
    {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q) {G : Y → X}
    (hG : ∀ y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G y) (y : Y) {z : ℂ}
    (hz : z ∈ (chartAt ℂ y).target) :
    liftQDHol q G y z = pbQD q (G ∘ (chartAt ℂ y).symm) z z := by
  let e := chartAt ℂ y
  have hb : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e.symm z :=
    mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ y) hz
  have h := pbQD_diagonal_comp_eq_liftQD hq hb (hG (e.symm z)) y (e.map_target hz)
  have hId : (fun w => e (e.symm w)) =ᶠ[𝓝 z] id := by
    filter_upwards [e.open_target.mem_nhds hz] with w hw
    exact e.right_inv hw
  change pbQD q (G ∘ e.symm) z z = liftQD q G y (e (e.symm z)) *
    deriv (fun w => e (e.symm w)) z ^ 2 at h
  rw [e.right_inv hz, hId.deriv_eq, deriv_id, one_pow, mul_one] at h
  rw [liftQDHol_eq hz]
  exact h.symm

/-- Injective holomorphic pullback has area at most the original
norm. It applies, in particular, to restriction to the regular
covering domain and to an open inclusion into a filled surface. -/
theorem quadDiffNorm_liftQDHol_le [SecondCountableTopology Y] [Nonempty Y]
    {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q) {G : Y → X}
    (hG : ∀ y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G y) (hi : Injective G) :
    quadDiffNorm (liftQDHol q G) ≤ quadDiffNorm q := by
  classical
  obtain ⟨a, P, hP, -⟩ := s82cmp_exists_chartPartition
    (fun y : Y => (chartAt ℂ y).source) (fun y => (chartAt ℂ y).open_source)
    (mem_chart_source ℂ) (fun _ => subset_rfl)
  let U (i : ℕ) := (chartAt ℂ (a i)).target
  let D (i : ℕ) := chartAt ℂ (a i) '' P i
  let e (i : ℕ) : ℂ → X := G ∘ (chartAt ℂ (a i)).symm
  have hD (i : ℕ) : D i ⊆ U i :=
    (image_mono (hP.1 i).1).trans (chartAt ℂ (a i)).image_source_eq_target.subset
  have hDmap (i : ℕ) : (chartAt ℂ (a i)).symm '' D i = P i :=
    (chartAt ℂ (a i)).symm_image_image_of_subset_source (hP.1 i).1
  have hI (i : ℕ) : e i '' D i = G '' P i := by
    change (G ∘ (chartAt ℂ (a i)).symm) '' D i = G '' P i
    rw [image_comp, hDmap]
  have hPair : Pairwise (Disjoint on fun i => e i '' D i) := by
    intro i j hij
    change Disjoint (e i '' D i) (e j '' D j)
    rw [hI i, hI j]
    apply Set.disjoint_left.2
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    exact Set.disjoint_left.1 (hP.2.1 hij) hx (hi he ▸ hy)
  have hHol (i : ℕ) (z : ℂ) (hz : z ∈ U i) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (e i) z :=
    (hG _).comp _ (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ (a i)) hz)
  have hInj (i : ℕ) : InjOn (e i) (U i) := hi.comp_injOn (chartAt ℂ (a i)).symm.injOn
  have h := tsum_lintegral_pbQD_le_quadDiffNorm_on hq e
    (fun i => (chartAt ℂ (a i)).open_target) (fun i => (hP.1 i).2) hD hHol hInj hPair
  have heq (i : ℕ) :
      (∫⁻ z in D i, ENNReal.ofReal ‖liftQDHol q G (a i) z‖) =
        ∫⁻ z in D i, ENNReal.ofReal ‖pbQD q (e i) z z‖ := by
    apply setLIntegral_congr_fun (hP.1 i).2
    intro z hz
    change ENNReal.ofReal ‖liftQDHol q G (a i) z‖ = ENNReal.ofReal ‖pbQD q (e i) z z‖
    rw [liftQDHol_eq_pbQD_chart_symm hq hG (a i) (hD i hz)]
  calc quadDiffNorm (liftQDHol q G)
      ≤ ∑' i, ∫⁻ z in D i, ENNReal.ofReal ‖liftQDHol q G (a i) z‖ := by
          unfold quadDiffNorm surfaceIntegral
          simp only [one_mul]
          exact (iInf_le _ a).trans ((iInf_le _ P).trans (iInf_le _ hP))
    _ ≤ quadDiffNorm q := by simpa only [heq] using h

end Thurston
