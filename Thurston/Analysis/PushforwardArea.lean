module

public import Thurston.Analysis.PushforwardHolomorphic
public import Thurston.Analysis.MeasurableBranchArea
public import LiZhongQC.Lemmas.FiniteTypeCover

@[expose] public section

/-! # Global finite area of the holomorphic covering pushforward -/

open Set Function Filter Topology Metric MeasureTheory LiZhongQC
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

variable {Y X : Type*} [TopologicalSpace Y] [SecondCountableTopology Y]
  [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
  [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [SecondCountableTopology X] [Nonempty X]

/-- Sum the actual inverse-sheet areas over a matched covering-disc partition.
These are integrals over disjoint subsets of the original source. The
quadratic pushforward therefore has at most the original total area. -/
theorem quadDiffNorm_pushforwardQD_le {q : Y → ℂ → ℂ} (hq : IsHolQuadDiff q)
    (hfin : quadDiffNorm q ≠ ⊤) {G : Y → X} {V : Set Y} (hV : IsOpen V)
    (hcov : IsCoveringMap (fun y : V => G y))
    (hG : ∀ y ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G y) :
    quadDiffNorm (pushforwardQD q G V) ≤ quadDiffNorm q := by
  classical
  have hex (a : X) : ∃ R > 0, ball (chartAt ℂ a a) R ⊆ (chartAt ℂ a).target :=
    mem_nhds_iff.1 ((chartAt ℂ a).open_target.mem_nhds
      ((chartAt ℂ a).map_source (mem_chart_source ℂ a)))
  choose R hR hD using hex
  let U (a : X) := (chartAt ℂ a).source ∩ chartAt ℂ a ⁻¹' ball (chartAt ℂ a a) (R a)
  have hUo a : IsOpen (U a) := (chartAt ℂ a).isOpen_inter_preimage isOpen_ball
  have hUU a : a ∈ U a := ⟨mem_chart_source ℂ a, mem_ball_self (hR a)⟩
  obtain ⟨x, P, hP, hPU⟩ := s82cmp_exists_chartPartition U hUo hUU (fun _ => inter_subset_left)
  let p : V → X := fun y => G y
  let I (i : ℕ) := p ⁻¹' {((chartAt ℂ (x i)).symm (chartAt ℂ (x i) (x i)))}
  let B (i : ℕ) := ball (chartAt ℂ (x i) (x i)) (R (x i))
  let W (i : ℕ) := chartAt ℂ (x i) '' P i
  have hWB (i : ℕ) : W i ⊆ B i := by
    rintro _ ⟨a, ha, rfl⟩
    exact (hPU i ha).2
  haveI (i : ℕ) : Countable (I i) := hcov.countable_fibre _
  choose b hb hbi hd hU' hsum using fun i =>
    exists_pushforwardQD_eq_tsum_pbQD_on_ball (q := q) hV hcov hG (x i) (hR (x i)) (hD (x i))
  have hmem (i : ℕ) (j : I i) (z : ℂ) (hz : z ∈ W i) : G (b i j z) ∈ P i := by
    have hp := (hb i j z (hWB i hz)).2.2
    obtain ⟨a, ha, rfl⟩ := hz
    rw [hp, (chartAt ℂ (x i)).left_inv ((hP.1 i).1 ha)]
    exact ha
  have hpair : Pairwise (Disjoint on fun a : Σ i, I i => b a.1 a.2 '' W a.1) := by
    rintro ⟨i, a⟩ ⟨j, a'⟩ hne
    by_cases hij : i = j
    · subst j
      exact (hd i (fun h => hne (congrArg (Sigma.mk i) h))).mono
        (image_mono (hWB i)) (image_mono (hWB i))
    · rw [Function.onFun, Set.disjoint_left]
      rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', he⟩
      exact Set.disjoint_left.1 (hP.2.1 hij) (hmem i a z hz)
        (congrArg G he ▸ hmem j a' z' hz')
  have hArea := tsum_lintegral_pbQD_le_quadDiffNorm_on hq
    (fun a : Σ i, I i => b a.1 a.2)
    (U := fun a => B a.1) (W := fun a => W a.1)
    (fun _ => isOpen_ball) (fun a => (hP.1 a.1).2) (fun a => hWB a.1)
    (fun a z hz => (hb a.1 a.2 z hz).2.1) (fun a => hbi a.1 a.2) hpair
  have hhol := isHolQuadDiff_pushforwardQD hq hfin hV hcov hG
  rw [quadDiffNorm, s26v_surfaceIntegral_eq_tsum hhol (fun _ => 1) hP]
  simp only [one_mul, ofReal_norm]
  refine le_trans (b := ∑' i, ∑' j : I i, ∫⁻ z in W i, ‖pbQD q (b i j) z z‖ₑ)
    (tsum_le_tsum fun i => ?_) ?_
  · calc
      ∫⁻ z in W i, ‖pushforwardQD q G V (x i) z‖ₑ
          ≤ ∫⁻ z in W i, ∑' j, ‖pbQD q (b i j) z z‖ₑ := by
        refine setLIntegral_mono' (hP.1 i).2 fun z hz => ?_
        rw [hsum i (hWB i hz)]
        exact eNorm_tsum_le_tsum_eNorm
      _ = ∑' j, ∫⁻ z in W i, ‖pbQD q (b i j) z z‖ₑ := by
        rw [lintegral_tsum]
        intro j
        have hd' := differentiableOn_pbQD_diagonal hq isOpen_ball (fun z hz => (hb i j z hz).2.1)
        exact ((hd'.continuousOn.mono (hWB i)).aestronglyMeasurable (hP.1 i).2).eNorm
  · rw [tsum_sigma'] at hArea
    simpa only [ofReal_norm] using hArea

end Thurston
