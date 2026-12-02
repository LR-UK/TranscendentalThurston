module

public import Thurston.Cylinder.BackgroundMetric
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
public import Mathlib.Geometry.Manifold.Riemannian.Basic

@[expose] public section

/-! # The background Riemannian metric (Stage 5.2, Q0002 step L2, first part)

A Riemann surface is a real smooth surface (Tau Ceti `IsManifold.restrictScalars_of_ne_zero`). On a
σ-compact Hausdorff one, its tangent bundle carries a smooth Riemannian metric (Tau Ceti
`nonempty_contMDiffRiemannianMetric`). Mathlib's `Manifold.riemannianEDist` then gives a path
metric inducing the topology (`PseudoEMetricSpace.ofRiemannianMetric`).

* `realManifold`: the real smooth structure of a Riemann surface.
* `exists_bgRiemannianMetric`: a smooth Riemannian metric on the tangent bundle.

Next: average the metric under `i` (Tau Ceti `VectorBundle/Riemannian/Hermitian.lean`), so that it
is conformal, `g = λ |dz|²`. Then `d₀ = riemannianEDist` is the path metric of `ds₀ = λ^{1/2}|dz|`.
-/

open Bundle Set
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

universe u

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- **A Riemann surface is a real smooth surface**, with the same charts. -/
theorem realManifold : IsManifold 𝓘(ℝ, ℂ) ∞ Y :=
  IsManifold.restrictScalars_of_ne_zero ∞ one_ne_zero (inferInstance : IsManifold 𝓘(ℂ) 1 Y)

/-- **A smooth Riemannian metric on the tangent bundle** of a σ-compact Hausdorff Riemann surface,
viewed as a real surface. -/
theorem exists_bgRiemannianMetric [T2Space Y] [SigmaCompactSpace Y] :
    letI : IsManifold 𝓘(ℝ, ℂ) ∞ Y := realManifold
    Nonempty (ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : ℕ∞ω) ℂ
      (fun y : Y => TangentSpace 𝓘(ℝ, ℂ) y)) := by
  let : IsManifold 𝓘(ℝ, ℂ) ∞ Y := realManifold
  exact TauCeti.nonempty_contMDiffRiemannianMetric (n := ⊤)

/-- **The background emetric `d₀`**: the Riemannian path distance of the background metric. By
construction (Mathlib `EMetricSpace.ofRiemannianMetric`) it induces the original topology. -/
@[instance_reducible]
def bgEMetric [T2Space Y] [T3Space Y] [SigmaCompactSpace Y] : EMetricSpace Y :=
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ Y := realManifold
  letI : RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ, ℂ) y) :=
    ⟨(Classical.choice exists_bgRiemannianMetric).toContinuousRiemannianMetric.toRiemannianMetric⟩
  EMetricSpace.ofRiemannianMetric 𝓘(ℝ, ℂ) Y

/-- **`d₀` induces the original topology.** -/
theorem bgEMetric_topology [T2Space Y] [T3Space Y] [SigmaCompactSpace Y] :
    (bgEMetric (Y := Y)).toUniformSpace.toTopologicalSpace = ‹TopologicalSpace Y› :=
  rfl

end Thurston
