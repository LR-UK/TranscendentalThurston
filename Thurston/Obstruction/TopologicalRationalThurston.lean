module

public import Thurston.Obstruction.TopologicalRationalTransport
public import Thurston.Obstruction.TopologicalSphereModelOrientation

@[expose] public section

/-! # The topological rational Thurston theorem on the sphere -/

open Set Function Filter Topology SurfaceDynamics LiZhongQC TauCeti TauCeti.RiemannSurface
open scoped Manifold ContDiff Matrix MatrixGroups
noncomputable section
namespace Thurston

local instance topologicalRationalThurstonSphereChartedSpace : ChartedSpace ℂ (OnePoint ℂ) :=
  OnePoint.instChartedSpace

local notation "Sphere" => OnePoint ℂ

/-- Regard a sphere map as defined on its whole source. -/
def totalSphereLocalMap (f : Sphere → Sphere) : LocalMap Sphere :=
  ⟨⊤, fun x => f (x : Sphere)⟩

@[simp]
theorem totalSphereLocalMap_totalize (f : Sphere → Sphere) :
    (totalSphereLocalMap f).totalize = f :=
  funext fun x => (totalSphereLocalMap f).totalize_eq (show x ∈ (univ : Set Sphere) from mem_univ x)

/-- The classical rational criterion for a positive topological sphere
branched cover of degree at least two, with a finite forward-invariant
marking containing the branch values. Outside the orbifold signature
`(2, 2, 2, 2)`, the absence of a Thurston obstruction is equivalent to
rational realisability by positively oriented topological markings, and
the rational map is unique up to Möbius conjugacy. -/
theorem topological_rational_thurston_of_classical_geometry
    {f : Sphere → Sphere} {A : Finset Sphere}
    (hForward : ∀ x ∈ A, f x ∈ A) (hNi : ¬ Injective f)
    (d : Sphere → ℕ) (hLocal : ∀ x, IsLocalPowerAt f x (d x))
    (hBranch : ∀ x, 1 < d x → f x ∈ A)
    (hPositive : ∃ x, d x = 1 ∧ HasPositiveLocalWinding f x)
    (hOrb : ¬ HasOrbifoldSignature2222 f d)
    (hApprox : HasRelativeSphereQuasiconformalApproximation)
    (hGeom : ∀ (B : Finset Sphere) (hex : ¬ IsExceptionalType 0 B.card 0),
      TeichM.MarkedThurstonGeometry (A := B)
        (hasGenus_zero_of_homeomorph_onePoint_complex (Homeomorph.refl Sphere)) hex) :
    ((∃ F : RatFunc ℂ, IsTopologicalRationalRealisation (totalSphereLocalMap f) (A : Set Sphere) F) ↔
      ¬ HasThurstonObstruction
        (f := totalSphereLocalMap f) (A := A) (fun x hx => hForward x hx)) ∧
    ∀ {F₁ F₂ : RatFunc ℂ},
      IsTopologicalRationalRealisation (totalSphereLocalMap f) (A : Set Sphere) F₁ →
      IsTopologicalRationalRealisation (totalSphereLocalMap f) (A : Set Sphere) F₂ →
      ∃ C : GL (Fin 2) ℂ, ∀ z : Sphere,
        MeromorphicFunction.ratFuncEquiv F₂ (C • z) =
          C • MeromorphicFunction.ratFuncEquiv F₁ z := by
  obtain ⟨β, G, hEq, _⟩ := exists_topological_totalSphere_model (Homeomorph.refl Sphere) d hLocal hNi
  obtain ⟨x, hdx, hW⟩ := hPositive
  have hReg : IsLocalPowerAt f x 1 := hdx ▸ hLocal x
  have hf : Continuous f := continuous_iff_continuousAt.2 fun y => (hLocal y).continuousAt
  have hβ := positiveSphereHomeomorph_of_holomorphic_sphere_model hf β G hEq hReg hW
  exact topological_rational_thurston_of_positive_sphere_model (A := A) rfl
    (fun y hy => hForward y hy) (by simpa only [totalSphereLocalMap_totalize] using hNi)
    d (by simpa only [totalSphereLocalMap_totalize] using hLocal)
    (by simpa only [totalSphereLocalMap_totalize] using hBranch)
    (by simpa only [totalSphereLocalMap_totalize] using hOrb)
    β hβ G (by simpa only [totalSphereLocalMap_totalize] using hEq) hApprox hGeom

end Thurston
