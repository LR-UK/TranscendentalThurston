module

public import Thurston.Proof.ChallengeQuadraticAmbient
public import Thurston.Analysis.BranchProjectionTransport
public import Thurston.Proof.FlatVariationSubdivision
public import Thurston.Proof.FlatPiecewiseChartLipschitz

@[expose] public section

open Set Function Filter Topology TopologicalSpace MeasureTheory Thurston LiZhongQC
open scoped Manifold ContDiff ENNReal NNReal Interval

noncomputable section
namespace TranscendentalThurston

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  (V : Opens X) [Nonempty V]

/-- Express the native differential in the restriction of an ambient
preferred chart, including charts centred at a deleted point. -/
theorem ambientDifferential_covariant_of_subtypeRestr
    (q : V → ℂ → ℂ) (hq : IsHolQuadDiff q) (a : X) :
    let e := (chartAt ℂ a).subtypeRestr (show Nonempty V from inferInstance)
    ∀ y z, z ∈ e.target → e.symm z ∈ (chartAt ℂ y).source →
      ambientDifferential V q a z =
        q y (chartAt ℂ y (e.symm z)) * deriv (chartAt ℂ y ∘ e.symm) z ^ 2 := by
  let e := (chartAt ℂ a).subtypeRestr (show Nonempty V from inferInstance)
  dsimp only
  intro y z hz hs
  have hA (w : ℂ) (hw : w ∈ e.target) :
      (e.symm w : X) = (chartAt ℂ a).symm w :=
    (chartAt ℂ a).subtypeRestr_symm_apply _ hw
  have hDom (w : ℂ) (hw : w ∈ e.target) : w ∈ differentialChartDomain V a :=
    ⟨hw.1, by
      change (chartAt ℂ a).symm w ∈ V.carrier
      rw [← hA w hw]
      exact (e.symm w).2⟩
  have hInv : (fun w : ℂ => differentialInverseChart V a w) =ᶠ[𝓝 z]
      (fun w : ℂ => e.symm w) := by
    filter_upwards [e.open_target.mem_nhds hz] with w hw
    exact Subtype.ext ((val_differentialInverseChart V a (hDom w hw)).trans (hA w hw).symm)
  have hZ := hInv.eq_of_nhds
  have hS : differentialInverseChart V a z ∈ (chartAt ℂ y).source := hZ.symm ▸ hs
  have hChange : (fun w => chartAt ℂ y (differentialInverseChart V a w)) =ᶠ[𝓝 z]
      chartAt ℂ y ∘ e.symm := hInv.fun_comp _
  have hMd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (differentialInverseChart V a) z :=
    mdifferentiableAt_differentialInverseChart V a (hDom z hz)
  unfold ambientDifferential
  rw [indicator_of_mem (hDom z hz), pbQD_diagonal_in_chart hq hMd y hS]
  dsimp only
  rw [hChange.deriv_eq, hZ]

end TranscendentalThurston

