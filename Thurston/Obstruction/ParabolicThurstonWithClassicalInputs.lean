module

public import Thurston.Obstruction.MarkedThurstonWithClassicalInputs
public import Thurston.Obstruction.PlaneInfiniteFibres
public import Thurston.Topology.SphereQuasiconformalOrientation
public import Thurston.Obstruction.ParabolicEntireCriterion

@[expose] public section

/-! # Parabolic meromorphic and entire Thurston criteria -/

open Set Filter Function Topology SurfaceDynamics LiZhongQC
open scoped Manifold ContDiff Classical
noncomputable section
namespace Thurston

local instance instChartedSpaceComplexOnePointParabolicClassicalInputs : ChartedSpace ℂ (OnePoint ℂ) := OnePoint.instChartedSpace
local notation "Sphere" => OnePoint ℂ

/-- The classical marked geometry at every nonexceptional marking of the sphere. -/
def HasSphereThurstonGeometry : Prop :=
  ∀ (B : Finset Sphere) (hex : ¬ IsExceptionalType 0 B.card 0),
    TeichM.MarkedThurstonGeometry (A := B)
      (hasGenus_zero_of_homeomorph_onePoint_complex (Homeomorph.refl Sphere)) hex

private theorem sphere_marked_criterion_of_classical_surface_geometry
    (hGeometry : HasSphereThurstonGeometry)
    {f : LocalMap Sphere} {B : Finset Sphere} (h : PullbackHyp (B : Set Sphere) f)
    (hex : ¬ IsExceptionalType 0 B.card 0)
    (hsource : (f.source : Set Sphere) = {OnePoint.infty}ᶜ)
    (hRegular : ∃ x₀ y : Sphere, y ∉ (B : Set Sphere) ∧
      {x | x ∈ connectedComponentIn (regDomain f (B : Set Sphere)) x₀ ∧ f.totalize x = y}.Infinite) :
    Nonempty (HolomorphicRealisation f (B : Set Sphere)) ↔ ¬ HasThurstonObstruction h.forward := by
  obtain ⟨x₀, y, hy, hInf⟩ := hRegular
  have hFull : ((f.source : Set Sphere) ∩ f.totalize ⁻¹' {y}).Infinite := by
    apply hInf.mono
    intro x hx
    change x ∈ connectedComponentIn (regDomain f (B : Set Sphere)) x₀ ∧ f.totalize x = y at hx
    have hxRegular : x ∈ regDomain f (B : Set Sphere) := connectedComponentIn_subset _ _ hx.1
    exact ⟨hxRegular.1, hx.2⟩
  have hDomain : (f.source : Set Sphere).Nonempty := by
    rw [hsource]
    exact ⟨((0 : ℂ) : Sphere), OnePoint.coe_ne_infty 0⟩
  exact (TeichM.marked_transcendental_thurston_of_classical_surface_geometry
    (hasGenus_zero_of_homeomorph_onePoint_complex (Homeomorph.refl Sphere))
    hex h hDomain (infinite_fibres_of_plane h hex hsource hy hFull) (hGeometry B hex)).1



/-- Meromorphic existence and affine uniqueness from classical marked geometry. -/
theorem oriented_meromorphic_thurston_of_classical_surface_geometry
    {f : LocalMap Sphere} {e : Sphere} (hfinite : f.postsingularSet.Finite)
    (hf : Continuous f.map) (ho : IsOpenMap f.map)
    (hsource : (f.source : Set Sphere) = {e}ᶜ)
    {y : Sphere} (hy : y ∈ f.regularValues)
    (hinf : ((f.source : Set Sphere) ∩ f.totalize ⁻¹' {y}).Infinite)
    (φ ψ : Sphere ≃ₜ Sphere) (hφ : PositiveSphereHomeomorph φ) (hψpos : PositiveSphereHomeomorph ψ)
    (hψ : ψ e = OnePoint.infty) {H : ℂ → Sphere}
    (hH : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) H) (hEq : ∀ z : ℂ, H z = φ (f.totalize (ψ.symm z)))
    (hApprox : ∀ (P : Finset Sphere) (a : Sphere ≃ₜ Sphere), PositiveSphereHomeomorph a →
      ∃ u : Sphere ≃ₜ Sphere, IsQuasiconformal u ∧ IsotopicToIdRel (P : Set Sphere) (u.trans a.symm))
    (hGeometry : HasSphereThurstonGeometry) :
    let A := hfinite.toFinset
    let hA : ∀ x : f.source, (x : Sphere) ∈ A → f.map x ∈ A := fun x hx => by
      exact hfinite.mem_toFinset.2 (f.map_mem_postsingularSet x (hfinite.mem_toFinset.1 hx))
    ((∃ F, IsOrientedMarkedMeromorphicRealisation f (A : Set Sphere) e F) ↔ ¬ HasThurstonObstruction hA) ∧
      ∀ F₁ F₂, IsOrientedMarkedMeromorphicRealisation f (A : Set Sphere) e F₁ →
        IsOrientedMarkedMeromorphicRealisation f (A : Set Sphere) e F₂ →
        ∃ (J : Sphere ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Sphere) (u v : ℂ),
          u ≠ 0 ∧ J OnePoint.infty = OnePoint.infty ∧
          (∀ z : ℂ, J z = ((u * z + v : ℂ) : Sphere)) ∧
          ∀ z : ℂ, F₂ (u * z + v) = J (F₁ z) := by
  exact oriented_meromorphic_thurston_of_nonexceptional_connected_criterion
    hfinite hf ho hsource hy hinf φ ψ hφ hψpos hψ hH hEq hApprox positiveSphereHomeomorph_of_isQuasiconformal
    (fun h hex hs _ hReg => sphere_marked_criterion_of_classical_surface_geometry hGeometry h hex hs hReg)

/-- Entire existence, the Lévy-cycle criterion, and affine uniqueness. -/
theorem oriented_entire_thurston_of_classical_surface_geometry
    {f : LocalMap Sphere} {e : Sphere} (hfinite : f.postsingularSet.Finite)
    (hf : Continuous f.map) (ho : IsOpenMap f.map)
    (hsource : (f.source : Set Sphere) = {e}ᶜ) (homit : e ∉ range f.map)
    {y : Sphere} (hy : y ∈ f.regularValues)
    (hinf : ((f.source : Set Sphere) ∩ f.totalize ⁻¹' {y}).Infinite)
    (φ ψ : Sphere ≃ₜ Sphere) (hφ : PositiveSphereHomeomorph φ) (hψpos : PositiveSphereHomeomorph ψ)
    (hψ : ψ e = OnePoint.infty) {H : ℂ → Sphere}
    (hH : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) H) (hEq : ∀ z : ℂ, H z = φ (f.totalize (ψ.symm z)))
    (hApprox : ∀ (P : Finset Sphere) (a : Sphere ≃ₜ Sphere), PositiveSphereHomeomorph a →
      ∃ u : Sphere ≃ₜ Sphere, IsQuasiconformal u ∧ IsotopicToIdRel (P : Set Sphere) (u.trans a.symm))
    (hGeometry : HasSphereThurstonGeometry) :
    let A := hfinite.toFinset
    let hA : ∀ x : f.source, (x : Sphere) ∈ A → f.map x ∈ A := fun x hx => by
      exact hfinite.mem_toFinset.2 (f.map_mem_postsingularSet x (hfinite.mem_toFinset.1 hx))
    ((∃ F, IsOrientedMarkedEntireRealisation f (A : Set Sphere) e F) ↔ ¬ HasLevyCycle hA) ∧
      ∀ F₁ F₂, IsOrientedMarkedEntireRealisation f (A : Set Sphere) e F₁ →
        IsOrientedMarkedEntireRealisation f (A : Set Sphere) e F₂ →
        ∃ u v : ℂ, u ≠ 0 ∧ ∀ z : ℂ, F₂ (u * z + v) = u * F₁ z + v := by
  exact oriented_entire_thurston_of_nonexceptional_connected_criterion
    hfinite hf ho hsource homit hy hinf φ ψ hφ hψpos hψ hH hEq hApprox positiveSphereHomeomorph_of_isQuasiconformal
    (fun h hex hs _ hReg => sphere_marked_criterion_of_classical_surface_geometry hGeometry h hex hs hReg)

end Thurston
