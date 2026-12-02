module

public import Thurston.Topology.SpherePackingTransport
public import Thurston.Obstruction.TotalSphereModel
public import Thurston.Obstruction.SmallMarkedSphereCover
public import Thurston.Teichmuller.FiniteTypeParameters

@[expose] public section

/-! # The packing bound on an arbitrary marked genus-zero surface -/

open Set Topology LiZhongQC
open scoped Manifold ContDiff
noncomputable section
namespace Thurston

local instance instChartedSpaceComplexOnePointGenusZeroPacking :
    ChartedSpace ℂ (OnePoint ℂ) := OnePoint.instChartedSpace

/-- Every nonexceptional marked sphere has the sharp (p-3)
bound on pairwise disjoint essential curve classes. -/
theorem curveClassPackingBound_of_genus_zero
    {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S}
    (hg : HasGenus S 0) (hex : ¬ IsExceptionalType 0 A.card 0) :
    CurveClassPackingBound A (A.card - 3) := by
  have hEuler := (not_isExceptionalType_iff_positive_euler_defect 0 A.card).mp hex
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  obtain ⟨β⟩ := exists_biholomorphic_sphere_of_hasGenus_zero hg
  obtain ⟨z, hz⟩ := exists_ne (β a)
  obtain ⟨C, -, hC⟩ := exists_sphere_coords_zero_infty hz
  exact sphere_curveClassPackingBound_of_marked_homeomorph (β.toHomeomorph.trans C.toHomeomorph)
    ha hC

end Thurston

