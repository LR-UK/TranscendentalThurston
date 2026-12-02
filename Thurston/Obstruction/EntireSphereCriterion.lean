module

public import Thurston.Obstruction.EntireFactorisationLimit
public import Thurston.Topology.SpherePackingTransport

@[expose] public section

/-! # The entire Levy criterion with the sphere packing bound discharged -/

open Set Topology SurfaceDynamics
open scoped Manifold ContDiff

namespace Thurston

/-- For an entire factorisation, the marked sphere existence criterion
implies the equivalent criterion in terms of Levy cycles. The finite-class
bound follows from the actual marked sphere. -/
theorem nonempty_topologicalHolomorphicRealisation_iff_no_levy_of_sphere_entire_factorisation
    {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {f : LocalMap S} {A : Finset S} {e : S}
    (hsource : (f.source : Set S) = {e}ᶜ)
    (α : S ≃ₜ OnePoint ℂ) (β : f.source ≃ₜ ℂ) (hα : α e = OnePoint.infty)
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) (hn : ∃ x y, F x ≠ F y)
    (hEq : ∀ x : f.source, α (f.map x) = (F (β x) : OnePoint ℂ))
    (hf : Continuous f.map) (ho : IsOpenMap f.map)
    (hinto : ∀ x : f.source, f.map x ∈ f.source)
    (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    (hsing : f.singularValues ⊆ (A : Set S))
    (hcrit : Nonempty (TopologicalHolomorphicRealisation f (A : Set S)) ↔ ¬ HasThurstonObstruction hA) :
    Nonempty (TopologicalHolomorphicRealisation f (A : Set S)) ↔ ¬ HasLevyCycle hA := by
  have hlimit := marked_omittedPoint_mem_closure_of_entire_factorisation α β hα hF hn hEq
  have homit : e ∉ range f.map := by
    rintro ⟨x, hx⟩
    have hmem : f.map x ∈ (f.source : Set S) := hinto x
    rw [hx, hsource] at hmem
    exact hmem (mem_singleton e)
  have he : e ∈ A := hsing (omitted_value_mem_singularValues_of_mem_closure hlimit homit)
  exact nonempty_topologicalHolomorphicRealisation_iff_no_levy_of_entire hsource β hf ho hinto hA hsing
    hlimit (sphere_curveClassPackingBound_of_marked_homeomorph α he hα) hcrit

end Thurston

