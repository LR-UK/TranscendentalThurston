module

public import Thurston.Levy.ConformalFlatBand
public import Thurston.Levy.TransverseCylinderSeparation

@[expose] public section

/-! # Distinct long-cylinder images have distinct core classes -/

open Set Topology LiZhongQC
open scoped Manifold ContDiff ENNReal
noncomputable section

namespace Thurston

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] {P : Finset X}

/-- Classical conformal parametrisation of the annulus between two
disjoint, freely homotopic analytic core curves. Both boundaries lie
in the coordinate, by extension across the analytic curves. -/
def HasConformalBandsBetweenFlatCores (q : puncturedOpens P → ℂ → ℂ) : Prop :=
  ∀ {v w : ℂ} (D : FlatCylChart (v • q)) (E : FlatCylChart (w • q)),
    Disjoint D.annulus.image E.annulus.image →
    UnorientedHomotopic D.annulus.core E.annulus.core →
    Nonempty (ConformalBandBetweenFlatCores D E)

/-- A common conformal band gives a cylinder meeting both maximal
cylinders. Their equal direction allows the maximality comparison. -/
theorem not_disjoint_maximal_cylinders_of_conformal_band
    {π : ℂ → X} (hπ : MS.IsHoloDiscCover (P : Set X) π)
    {q : puncturedOpens P → ℂ → ℂ} (hq : IsHolQuadDiff q)
    {v w : ℂ} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (D : FlatCylChart (v • q)) (E : FlatCylChart (w • q))
    (hD : D.IsMaximal) (hE : E.IsMaximal) (B : ConformalBandBetweenFlatCores D E) :
    ¬ Disjoint D.annulus.image E.annulus.image := by
  obtain ⟨he, F, hDF, hEF⟩ := exists_common_flatCylinder_of_conformal_band hq hv hw D E B
  subst w
  have hq' := (holQuadDiffSubmodule _).smul_mem v hq
  have hNo : ∀ H : ℂ → puncturedOpens P, (∀ z, s26v_a_IsNatAt (-(v • q)) H z) → False :=
    no_entire_natural_of_disc_cover hπ (U := puncturedOpens P) subset_rfl
  have hFsub : F.annulus.image ⊆ E.annulus.image := by
    rw [F.image_annulus, E.image_annulus]
    rw [E.image_annulus, F.image_annulus] at hEF
    exact E.image_subset_of_nonempty_inter_of_maximal hq' hNo F hE hEF
  obtain ⟨x, hx, hxF⟩ := hDF
  exact fun hd => Set.disjoint_left.1 hd hx (hFsub hxF)

/-- Long maximal cylinders admitting the classical conformal band
for disjoint homotopic cores have the same image when their cores
represent the same marked class. -/
theorem long_maximal_cylinder_image_eq_of_core_homotopic
    {π : ℂ → X} (hπ : MS.IsHoloDiscCover (P : Set X) π)
    {q : puncturedOpens P → ℂ → ℂ} (hq : IsHolQuadDiff q)
    (hBands : HasConformalBandsBetweenFlatCores q)
    {v w : ℂ} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (D : FlatCylChart (v • q)) (E : FlatCylChart (w • q))
    (hD : D.IsMaximal) (hE : E.IsMaximal)
    (hmD : 1 < D.annulus.mod) (hmE : 1 < E.annulus.mod)
    (hCore : UnorientedHomotopic D.annulus.core E.annulus.core) :
    D.annulus.image = E.annulus.image := by
  rcases D.image_eq_or_disjoint_of_one_lt_mod hπ hq hv hw E hD hE hmD hmE with he | hd
  · exact he
  · obtain ⟨B⟩ := hBands D E hd hCore
    exact (not_disjoint_maximal_cylinders_of_conformal_band hπ hq hv hw D E hD hE B hd).elim

end Thurston

