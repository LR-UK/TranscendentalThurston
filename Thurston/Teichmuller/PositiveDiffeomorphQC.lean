module

public import Thurston.Teichmuller.CompactSmoothQC
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.ExtChartAt

@[expose] public section

/-! # Positive real diffeomorphisms of compact Riemann surfaces -/

open Set Function LiZhongQC TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold
noncomputable section
namespace Thurston

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y]

/-- A real C¹ diffeomorphism of Riemann surfaces has positive
coordinate Jacobian at each point if it preserves the canonical complex
orientations. Its chart expressions are real C¹. -/
theorem positive_diffeomorph_localExpr
    (f : X ≃ₘ^1⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Y)
    (hPos : ∀ x, Manifold.Orientation.IsOrientationPreservingAt
      (.mk (complexOrientationLift ℂ X)) (.mk (complexOrientationLift ℂ Y)) f x) :
    (∀ x : X, ContDiffOn ℝ 1 (localExpr f.toHomeomorph x) (localDomain f.toHomeomorph x)) ∧
      ∀ x : X, 0 < jacobian (localExpr f.toHomeomorph x) (chartAt ℂ x x) := by
  have hC (x : X) (z : ℂ) (hz : z ∈ localDomain f.toHomeomorph x) :
      ContDiffAt ℝ 1 (localExpr f.toHomeomorph x) z := by
    have he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, ℂ)) (n := 1) x
    have he' := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, ℂ)) (n := 1) (f x)
    have hB := contMDiffAt_symm_of_mem_maximalAtlas he hz.1
    have hA := contMDiffAt_of_mem_maximalAtlas he' hz.2
    exact (((hA.comp _ f.contMDiff.contMDiffAt).comp z hB).contDiffAt)
  refine ⟨fun x z hz => (hC x z hz).contDiffWithinAt, ?_⟩
  intro x
  let l := complexOrientationLift ℂ X
  let l' := complexOrientationLift ℂ Y
  have hx := mem_chart_source ℂ x
  have hfx := mem_chart_source ℂ (f x)
  have hSame : l'.modelOrientation =
      _root_.Orientation.map (Fin (Module.finrank ℝ ℂ))
        (ContinuousLinearEquiv.refl ℝ ℂ).toLinearEquiv l.modelOrientation := by
    change l'.modelOrientation = _root_.Orientation.map _ (LinearEquiv.refl ℝ ℂ) l.modelOrientation
    rw [Orientation.map_refl, Equiv.refl_apply]
    simp [l, l']
  have hDet := l.signAt_mul_signAt_mul_det_pos l' (ContinuousLinearEquiv.refl ℝ ℂ)
    hSame (hPos x) hx hfx
  have hs₁ : l.signAt x x = 1 :=
    (l.signAt_of_mem hx).trans (complexOrientationLift_sign x ⟨x, hx⟩)
  have hs₂ : l'.signAt (f x) (f x) = 1 :=
    (l'.signAt_of_mem hfx).trans (complexOrientationLift_sign (f x) ⟨f x, hfx⟩)
  have hMem : chartAt ℂ x x ∈ localDomain f.toHomeomorph x := by
    refine ⟨(chartAt ℂ x).map_source hx, ?_⟩
    change f ((chartAt ℂ x).symm (chartAt ℂ x x)) ∈ (chartAt ℂ (f x)).source
    rwa [(chartAt ℂ x).left_inv hx]
  have hd := (hC x _ hMem).differentiableAt one_ne_zero
  have hId : ((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ →L[ℝ] ℂ) =
      ContinuousLinearMap.id ℝ ℂ := by
    ext z
    rfl
  have hFormula : (extChartAt 𝓘(ℝ, ℂ) (f x) : Y → ℂ) ∘ (f : X → Y) ∘
      (chartAt ℂ x).symm = localExpr f.toHomeomorph x := by
    funext z
    exact extChartAt_model_apply_eq_chartAt_apply _
  rw [← det_fderiv_eq_jacobian hd]
  change 0 < (fderiv ℝ (localExpr f.toHomeomorph x) (chartAt ℂ x x)).det
  simpa only [hs₁, hs₂, Units.val_one, Int.cast_one, one_mul, hId, ContinuousLinearMap.id_comp,
    modelWithCornersSelf_coe, range_id, fderivWithin_univ, extChartAt_model_symm_eq_chartAt_symm,
    extChartAt_model_apply_eq_chartAt_apply, hFormula] using hDet

/-- A positive C¹ diffeomorphism of a compact Riemann surface is
quasiconformal with one uniform distortion bound. -/
theorem isQuasiconformal_of_orientationPreserving_diffeomorph [CompactSpace X]
    (f : X ≃ₘ^1⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Y)
    (hPos : ∀ x, Manifold.Orientation.IsOrientationPreservingAt
      (.mk (complexOrientationLift ℂ X)) (.mk (complexOrientationLift ℂ Y)) f x) :
    IsQuasiconformal f.toHomeomorph := by
  obtain ⟨hC, hJ⟩ := positive_diffeomorph_localExpr f hPos
  exact isQuasiconformal_of_compact_contDiff_localExpr f.toHomeomorph hC hJ

end Thurston
