module

public import LiZhongQC.Ch06.S22_RiemannSurfaces
public import Jacobians.SphereTopology.VanKampen
public import Mathlib.Topology.Compactification.OnePoint.Sphere
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section

/-! # A closed surface homeomorphic to the Riemann sphere has genus zero -/

open Set Topology LiZhongQC

namespace Thurston

/-- Topological genus zero follows from a sphere homeomorphism, since
the sphere fundamental group and the genus-zero surface group are trivial. -/
theorem hasGenus_zero_of_homeomorph_onePoint_complex
    {X : Type*} [TopologicalSpace X] (e : X ≃ₜ OnePoint ℂ) : HasGenus X 0 := by
  let s := onePointEquivSphereOfFinrankEq (ι := Fin 3) (V := ℂ) (by simp [Complex.finrank_real_complex])
  let E := e.trans s
  letI : SimplyConnectedSpace X := E.toHomotopyEquiv.simplyConnectedSpace
  letI : Subsingleton (surfaceGroup 0) := (PresentedGroup.mk_surjective _).subsingleton
  refine ⟨e.symm.compactSpace, fun x => ⟨?_⟩⟩
  exact MulEquiv.ofBijective (1 : FundamentalGroup X x →* surfaceGroup 0)
    ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨1, Subsingleton.elim _ _⟩⟩

end Thurston
