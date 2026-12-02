module

public import Thurston.Obstruction.RealiseSphereIsotopyClass
public import Thurston.Topology.UnmarkedSphereAmbientIsotopy

@[expose] public section

/-! # Quasiconformal realisation of marked sphere isotopy classes -/

namespace Thurston

/-- Every positive sphere homeomorphism has a quasiconformal representative
in its isotopy class relative to any finite set of marked points. -/
theorem hasRelativeSphereQuasiconformalRealisation :
    HasRelativeSphereQuasiconformalApproximation :=
  hasRelativeSphereQuasiconformalRealisation_of_unmarked_isotopy
    isIsotopicToId_of_positiveSphereHomeomorph

end Thurston
