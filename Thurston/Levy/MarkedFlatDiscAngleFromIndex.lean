module

public import Thurston.Levy.ClassicalMarkedSurfaceGeometry
public import Thurston.Levy.FlatDiscAngleFromBorderedIndex

@[expose] public section

/-! # Flat disk angles from the marked bordered index -/

open Set LiZhongQC
open scoped Manifold ContDiff

namespace Thurston

/-- The bordered index supplies the flat disk exclusion on every
marked structure of the reference surface. -/
theorem MarkedFlatGeometry.disc_angle_of_bordered_index
    {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
    [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    {A : Finset S} {g : ℕ} (G : MarkedFlatGeometry A) (hg : HasGenus S g)
    (m : MarkedStructure S) (q : puncturedOpens (m.markImage A) → ℂ → ℂ)
    (hq : IsHolQuadDiff q) (hqfin : quadDiffNorm q ≠ ⊤) : FlatDiscAngleFormula q := by
  have : ConnectedSpace m.carrier := m.marking.surjective.connectedSpace m.marking.continuous
  have : CompactSpace m.carrier := m.marking.compactSpace
  have : SecondCountableTopology m.carrier := m.marking.symm.secondCountableTopology
  have hM : HasGenus m.carrier g := hasGenus_of_homeomorph hg (X := LZBridge.closedRS m.carrier) m.marking
  exact flatDiscAngleFormula_of_borderedQuadraticIndex hM (G.bordered_index m) hq hqfin

end Thurston

