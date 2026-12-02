module

public import Thurston.Topology.FiniteAnnulusLift

@[expose] public section

/-! # Large stable annuli give large modulus in a named cap lift -/

open Set Function Filter Topology LiZhongQC
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Thurston

/-- The modulus of one named cap lift is bounded below by the
modulus of the placed downstairs annulus divided by the degree of
the lift. This uses the same lift used to name the cap boundary. -/
theorem closed_cap_lift_modulus_ge
    {Y X Z : Type*}
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [TopologicalSpace Z] [ChartedSpace ℂ Z]
    {p : Y → X} (hp : IsCoveringMap p)
    (hpd : ∀ y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) p y)
    (J : C(Y, Z)) (hJ : Injective J) (hJh : ∀ y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) J y)
    (D : ConfAnnulus X) (L : ClosedCircleLift p D.core) {α : C(Circle, Z)}
    (hCls : UnorientedHomotopic (J.comp L.loop) α) :
    D.mod * ((L.degree : ℕ) : ℝ≥0∞)⁻¹ ≤ curveMod α := by
  let F := D.radialLift hp L
  let A := (F.annulus hp hpd).map J hJh hJ
  have hA : A.HasCore α := by
    have h := (ContinuousMap.Homotopic.refl J).comp (F.annulus_core_homotopic hp hpd)
    exact UnorientedHomotopic.trans (Or.inl h) hCls
  have hEq : A.mod = D.mod * ((L.degree : ℕ) : ℝ≥0∞)⁻¹ := by
    change (F.annulus hp hpd).mod = _
    rw [F.mod_annulus hp hpd, ENNReal.ofReal_div_of_pos (by exact_mod_cast L.degree_pos),
      ENNReal.ofReal_natCast, div_eq_mul_inv, ConfAnnulus.mod_eq]
  rw [← hEq]
  exact A.mod_le_curveMod hA

end Thurston