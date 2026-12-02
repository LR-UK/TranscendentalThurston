module

public import Thurston.Teichmuller.ParabolicCoordinates
public import Thurston.Teichmuller.OpenHolomorphicDiscrete
public import Thurston.Teichmuller.RegularDomainCover

@[expose] public section

/-! # The quasiregular representative of a parabolic topological map -/

open Set Filter Function Topology SurfaceDynamics
open scoped Manifold ContDiff
noncomputable section
namespace Thurston

local instance instChartedSpaceComplexOnePointParabolicQuasiregularRepresentative : ChartedSpace ℂ (OnePoint ℂ) := OnePoint.instChartedSpace
local notation "Sphere" => OnePoint ℂ

variable {S : Type*} [TopologicalSpace S] {f : LocalMap S} {e : S}

/-- The independent parabolic coordinates make a holomorphic partial
map. Post-composing with the marking replacement gives a uniformly
quasiconformal map on the regular domain and discrete fibres on the
entire punctured sphere. -/
theorem localQC_of_parabolic_replacement
    {A : Set S} (hA : A.Finite) (hs : f.singularValues ⊆ A)
    (hsource : (f.source : Set S) = {e}ᶜ) (ho : IsOpenMap f.map)
    (φ ψ : S ≃ₜ Sphere) (hψ : ψ e = OnePoint.infty)
    {H : ℂ → Sphere} (hH : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) H)
    (heq : ∀ z : ℂ, H z = φ (f.totalize (ψ.symm z)))
    (a : Sphere ≃ₜ Sphere) {K : ℝ} (hQC : IsKQuasiconformal K a) :
    let g := f.coordinateRepresentative (φ.trans a) ψ
    let B := (φ.trans a) '' A
    Continuous g.map ∧ IsOpenMap g.map ∧
      IsLocallyKQCOn K g.totalize (regDomain g B) ∧
      ∀ x ∈ (g.source : Set Sphere), ∀ᶠ z in 𝓝[≠] x, g.totalize z ≠ g.totalize x := by
  intro g B
  let g₀ := f.coordinateRepresentative φ ψ
  let C := φ '' A
  have hHol := coordinateRepresentative_holomorphic_of_parabolic_expression hsource φ ψ hψ hH heq
  have hCont : Continuous g₀.map := by
    apply ((continuousOn_iff_continuous_domRestrict).1 hHol.continuousOn).congr
    intro x
    exact g₀.totalize_eq x.2
  have hO := f.isOpenMap_coordinateRepresentative φ ψ ho
  have hDom (x : S) : ψ x ∈ g₀.source ↔ x ∈ f.source := by
    change ψ.symm (ψ x) ∈ f.source ↔ x ∈ f.source
    rw [ψ.symm_apply_apply]
  have hMap (x : f.source) : g₀.map ⟨ψ (x : S), (hDom x).2 x.2⟩ = φ (f.map x) := by
    change φ (f.map ⟨ψ.symm (ψ x), _⟩) = φ (f.map x)
    congr 2
    exact Subtype.ext (ψ.symm_apply_apply (x : S))
  have hs₀ : g₀.singularValues ⊆ C := by
    rw [f.singularValues_eq_image_of_coordinate_change g₀ φ ψ hDom hMap]
    exact image_mono hs
  have hDis : ∀ x ∈ (g₀.source : Set Sphere), ∀ᶠ z in 𝓝[≠] x, g₀.totalize z ≠ g₀.totalize x := by
    intro x hx
    apply eventually_ne_of_open_holomorphic g₀.source.isOpen
      (fun y hy => hHol.mdifferentiableAt (g₀.source.isOpen.mem_nhds hy))
      (fun _ hW hWsub => LocalMap.isOpen_image_totalize_of_subset g₀ hO hW hWsub)
      (fun y => perfectSpace_iff_forall_not_isolated.1 inferInstance y) hx
  have hClosed : IsClosed C := (hA.image φ).isClosed
  have hRegO := isOpen_regDomain hCont hClosed
  have hLoc := isLocallyKQCOn_one_of_mdifferentiableAt_of_locallyInjOn hRegO
    (fun x hx => hHol.mdifferentiableAt (g₀.source.isOpen.mem_nhds hx.1))
    (locallyInjOn_regDomain hCont hClosed hs₀)
  have hcomp : EqOn g.totalize (a ∘ g₀.totalize) (g₀.source : Set Sphere) := by
    intro x hx
    have hx' : x ∈ g.source := hx
    change g.totalize x = a (g₀.totalize x)
    rw [f.coordinateRepresentative_totalize (φ.trans a) ψ hx',
      f.coordinateRepresentative_totalize φ ψ hx]
    rfl
  have hB : B = a '' C := by
    change (φ.trans a) '' A = a '' (φ '' A)
    rw [image_image]
    rfl
  have hReg : regDomain g B = regDomain g₀ C := by
    ext x
    change (x ∈ (g₀.source : Set Sphere) ∧ g.totalize x ∉ B) ↔
      (x ∈ (g₀.source : Set Sphere) ∧ g₀.totalize x ∉ C)
    by_cases hx : x ∈ (g₀.source : Set Sphere)
    · rw [hcomp hx, hB, Function.comp_apply, a.injective.mem_set_image]
    · simp only [hx, false_and]
  refine ⟨a.continuous.comp hCont, f.isOpenMap_coordinateRepresentative (φ.trans a) ψ ho, ?_, ?_⟩
  · rw [hReg]
    exact ((one_mul K) ▸ hLoc.comp hQC).congrOn
      (fun x hx => (hcomp hx.1).symm)
  · intro x hx
    have h₀ : x ∈ (g₀.source : Set Sphere) := hx
    have hEv : ∀ᶠ z in 𝓝 x, z ∈ (g₀.source : Set Sphere) := g₀.source.isOpen.mem_nhds h₀
    filter_upwards [hEv.filter_mono nhdsWithin_le_nhds, hDis x h₀] with z hz hne he
    exact hne (a.injective ((hcomp hz).symm.trans (he.trans (hcomp h₀))))

end Thurston
