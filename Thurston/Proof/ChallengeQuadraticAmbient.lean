module

public import Thurston.Proof.ChallengeQuadraticRestrict
public import Thurston.Analysis.BranchIntrinsicArea
public import Thurston.Analysis.BranchNormal
public import Thurston.Analysis.ParametrisedPullbackComposition

@[expose] public section

open Set Filter Function Topology TopologicalSpace MeasureTheory Thurston LiZhongQC
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace TranscendentalThurston

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

/-- The part of the ambient chart target corresponding to the open surface. -/
def differentialChartDomain (V : Opens X) (a : X) : Set ℂ :=
  (chartAt ℂ a).target ∩ (chartAt ℂ a).symm ⁻¹' V.carrier

theorem isOpen_differentialChartDomain (V : Opens X) (a : X) :
    IsOpen (differentialChartDomain V a) :=
  (chartAt ℂ a).isOpen_inter_preimage_symm V.isOpen

/-- The ambient inverse chart, restricted to the open surface. -/
def differentialInverseChart (V : Opens X) [Nonempty V] (a : X) : ℂ → V :=
  codRestrictOpens V (chartAt ℂ a).symm (Classical.choice ‹Nonempty V›)

theorem val_differentialInverseChart (V : Opens X) [Nonempty V] (a : X)
    {z : ℂ} (hz : z ∈ differentialChartDomain V a) :
    (differentialInverseChart V a z : X) = (chartAt ℂ a).symm z :=
  val_codRestrictOpens hz.2

theorem mdifferentiableAt_differentialInverseChart (V : Opens X) [Nonempty V] (a : X)
    {z : ℂ} (hz : z ∈ differentialChartDomain V a) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (differentialInverseChart V a) z :=
  mdifferentiableAt_codRestrictOpens _ (isOpen_differentialChartDomain V a)
    (fun _ hw => hw.2) hz
    ((((contMDiffOn_chart_symm (I := 𝓘(ℂ)) (n := ω) (x := a)) z hz.1).contMDiffAt
      ((chartAt ℂ a).open_target.mem_nhds hz.1)).mdifferentiableAt (by simp))

theorem injOn_differentialInverseChart (V : Opens X) [Nonempty V] (a : X) :
    InjOn (differentialInverseChart V a) (differentialChartDomain V a) := by
  intro z hz w hw h
  apply (chartAt ℂ a).symm.injOn hz.1 hw.1
  exact (val_differentialInverseChart V a hz).symm.trans
    ((congrArg Subtype.val h).trans (val_differentialInverseChart V a hw))

/-- Express a native quadratic differential on the punctured surface
in the preferred charts of the ambient compact surface. -/
def ambientDifferential (V : Opens X) [Nonempty V] (q : V → ℂ → ℂ) : X → ℂ → ℂ :=
  fun a => (differentialChartDomain V a).indicator
    (fun z => pbQD q (differentialInverseChart V a) z z)

private theorem pbQD_diagonal_eventuallyEq {V : Opens X} {q : V → ℂ → ℂ}
    {g h : ℂ → V} {z : ℂ} (he : g =ᶠ[𝓝 z] h) :
    pbQD q g z z = pbQD q h z z := by
  have hc := he.self_of_nhds
  have ht : pbLocal g z =ᶠ[𝓝 z] pbLocal h z := by
    filter_upwards [he] with w hw
    simp only [pbLocal, chartAt_complex z, OpenPartialHomeomorph.refl_symm,
      OpenPartialHomeomorph.refl_apply, Function.comp_apply, id_eq, hc, hw]
  unfold pbQD
  rw [ht.self_of_nhds, ht.deriv_eq, hc]

/-- The coefficients in the ambient charts satisfy the tensor
transition law and holomorphy away from the marks. -/
theorem isHolomorphicDifferential_ambient (V : Opens X) [Nonempty V]
    {q : V → ℂ → ℂ} (hq : IsHolQuadDiff q) :
    IsHolomorphicDifferential 2 V.carrier (ambientDifferential V q) := by
  refine ⟨fun a => ?_, fun a b x hx ha hb => ?_⟩
  · change DifferentiableOn ℂ (ambientDifferential V q a) (differentialChartDomain V a) ∧
      EqOn (ambientDifferential V q a) 0 (differentialChartDomain V a)ᶜ
    exact ⟨(differentiableOn_pbQD_diagonal hq (isOpen_differentialChartDomain V a)
      (fun _ hz => mdifferentiableAt_differentialInverseChart V a hz)).congr
        (fun _ hz => indicator_of_mem hz _), fun _ hz => indicator_of_notMem hz _⟩
  · let z := chartAt ℂ a x
    let w := chartAt ℂ b x
    let τ := chartAt ℂ b ∘ (chartAt ℂ a).symm
    have hz : z ∈ differentialChartDomain V a :=
      ⟨(chartAt ℂ a).map_source ha, by
        change (chartAt ℂ a).symm (chartAt ℂ a x) ∈ V.carrier
        rwa [(chartAt ℂ a).left_inv ha]⟩
    have hw : w ∈ differentialChartDomain V b :=
      ⟨(chartAt ℂ b).map_source hb, by
        change (chartAt ℂ b).symm (chartAt ℂ b x) ∈ V.carrier
        rwa [(chartAt ℂ b).left_inv hb]⟩
    have hTw : τ z = w := congrArg (chartAt ℂ b) ((chartAt ℂ a).left_inv ha)
    have hτ : DifferentiableAt ℂ τ z := by
      apply mdifferentiableAt_iff_differentiableAt.1
      have hs := (((contMDiffOn_chart_symm (I := 𝓘(ℂ)) (n := ω) (x := a)) z hz.1).contMDiffAt
        ((chartAt ℂ a).open_target.mem_nhds hz.1)).mdifferentiableAt (by simp)
      have ht := (((contMDiffOn_chart (I := 𝓘(ℂ)) (n := ω) (x := b)) x hb).contMDiffAt
        ((chartAt ℂ b).open_source.mem_nhds hb)).mdifferentiableAt (by simp)
      rw [← (chartAt ℂ a).left_inv ha] at ht
      exact ht.comp z hs
    have he : differentialInverseChart V a =ᶠ[𝓝 z] differentialInverseChart V b ∘ τ := by
      have hAround := hτ.continuousAt.preimage_mem_nhds
        (hTw.symm ▸ (isOpen_differentialChartDomain V b).mem_nhds hw)
      have hOverlap : (chartAt ℂ a).symm ⁻¹' (chartAt ℂ b).source ∈ 𝓝 z :=
        ((chartAt ℂ a).continuousOn_symm.continuousAt
          ((chartAt ℂ a).open_target.mem_nhds hz.1)).preimage_mem_nhds
            ((chartAt ℂ b).open_source.mem_nhds (by rwa [(chartAt ℂ a).left_inv ha]))
      filter_upwards [(isOpen_differentialChartDomain V a).mem_nhds hz, hAround, hOverlap]
        with u hu hu' hS
      apply Subtype.ext
      change (differentialInverseChart V a u : X) = (differentialInverseChart V b (τ u) : X)
      rw [val_differentialInverseChart V a hu, val_differentialInverseChart V b hu']
      exact ((chartAt ℂ b).left_inv hS).symm
    have hDeriv := mdifferentiableAt_differentialInverseChart V b (hTw.symm ▸ hw)
    change (differentialChartDomain V a).indicator _ z =
      (differentialChartDomain V b).indicator _ w * deriv τ z ^ 2
    rw [indicator_of_mem hz, indicator_of_mem hw, pbQD_diagonal_eventuallyEq he,
      pbQD_diagonal_comp_complex hq hτ hDeriv, hTw]

end TranscendentalThurston


