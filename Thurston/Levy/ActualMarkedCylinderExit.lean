module

public import Thurston.Levy.RayCylinderThresholdExit
public import Thurston.Levy.TransverseCylinderSeparation
public import Thurston.Teichmuller.DescentDischarge
public import Thurston.Teichmuller.GeodesicRayCoordinates

@[expose] public section

/-! # Threshold separation on the exact marked ray -/

open Set Topology LiZhongQC
open scoped Manifold ContDiff ENNReal NNReal
noncomputable section

namespace Thurston

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S} {g : ℕ}

/-- In the absence of vertical cylinders at the base, every actual
maximal long cylinder has the scalar decay profile and disjointness
needed for the concentration argument. -/
theorem exists_marked_ray_cylinder_threshold_separation
    (hg : HasGenus S g) (hex : ¬ IsExceptionalType g A.card 0)
    (m₀ : MarkedStructure S) (m : ℝ≥0 → MarkedStructure S)
    {q : puncturedOpens (m₀.markImage A) → ℂ → ℂ} (hNo : IsEmpty (FlatCylChart q))
    (r : ∀ t, puncturedOpens ((m t).markImage A) → ℂ → ℂ)
    (hT : ∀ t, IsTeichmullerMap (((m₀.puncturedMarking A).symm.trans ((m t).puncturedMarking A)))
      q (r t) (teichRayParameter t))
    (b : ℝ≥0 → ℂ) (hb : ∀ t, b t ≠ 0) {K₀ : ℝ} (hK₀ : 1 < K₀)
    {t : ℝ≥0} {v : ℂ} (hv : ‖v‖ = 1) (D : FlatCylChart (v • (b t • r t)))
    (hD : D.IsMaximal) (hmod : ENNReal.ofReal K₀ < D.annulus.mod) :
    let T (t : ℝ≥0) := (m₀.puncturedMarking A).symm.trans ((m t).puncturedMarking A)
    ∃ B a d : ℝ, 0 < B ∧ a ≠ 0 ∧ K₀ < tiltedMod B a d t ∧
      ∀ u : ℝ≥0, tiltedMod B a d u = K₀ →
        Disjoint ((T t).symm '' D.annulus.image)
          ((T u).symm '' longMaximalFlatCylinderRegion (b u • r u) (ENNReal.ofReal K₀)) := by
  intro T
  have hK : 0 < K₀ := zero_lt_one.trans hK₀
  have hK' : 1 < ENNReal.ofReal K₀ := by
    simpa only [ENNReal.ofReal_one] using (ENNReal.ofReal_lt_ofReal_iff hK).2 hK₀
  apply exists_ray_cylinder_threshold_separation hNo T r (fun t => teichRayParameter t)
    hT (fun t => stretch_teichRayParameter t.2) b hb hK _ hv D hD hmod
  intro t v w hv hw D E hD hE hmod hmodE
  obtain ⟨π, hπ⟩ := (m t).exists_isHoloDiscCover_image hg hex A rfl
  have hπ' : MS.IsHoloDiscCover (((m t).markImage A : Finset _) : Set _) π := by
    simpa only [MarkedStructure.markImage, Finset.coe_image] using hπ
  exact disjoint_maximal_unitCylinders_of_threshold hπ'
    ((holQuadDiffSubmodule _).smul_mem (b t) (hT t).terminal) hv hw D E hD hE hK' hmod hmodE

end Thurston

