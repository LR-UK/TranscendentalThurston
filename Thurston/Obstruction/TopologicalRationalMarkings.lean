module

public import Thurston.Obstruction.MarkedRationalRealisation
public import Thurston.Topology.SphereQuasiconformalOrientation
public import Thurston.Teichmuller.TopologicalToQC
public import Thurston.Teichmuller.LiftTotalMapIsotopy
public import Thurston.Teichmuller.DiscreteMarkedPullbackHyp

@[expose] public section

/-! # Topological markings for a rational realisation of a total sphere map -/

open Set Function Filter Topology SurfaceDynamics LiZhongQC TauCeti TauCeti.RiemannSurface
open scoped Manifold ContDiff
noncomputable section
namespace Thurston

local instance topologicalRationalMarkingsSphereChartedSpace : ChartedSpace ℂ (OnePoint ℂ) :=
  OnePoint.instChartedSpace

local notation "Sphere" => OnePoint ℂ

/-- The relative quasiconformal approximation theorem for positively oriented
sphere homeomorphisms with finitely many marked points. -/
def HasRelativeSphereQuasiconformalApproximation : Prop :=
  ∀ (A : Finset Sphere) (α : Sphere ≃ₜ Sphere), PositiveSphereHomeomorph α →
    ∃ a : Sphere ≃ₜ Sphere, IsQuasiconformal a ∧ IsotopicToIdRel (A : Set Sphere) (a.trans α.symm)

/-- Rational realisation by two positively oriented topological markings
isotopic relative to the marked points. -/
def IsTopologicalRationalRealisation (f : LocalMap Sphere) (A : Set Sphere) (F : RatFunc ℂ) : Prop :=
  ∃ α β : Sphere ≃ₜ Sphere, PositiveSphereHomeomorph α ∧ PositiveSphereHomeomorph β ∧
    IsotopicToIdRel A (β.trans α.symm) ∧
    ∀ x, MeromorphicFunction.ratFuncEquiv F (β x) = α (f.totalize x)

theorem IsMarkedRationalRealisation.toTopologicalRationalRealisation
    {f : LocalMap Sphere} {A : Set Sphere} {F : RatFunc ℂ}
    (h : IsMarkedRationalRealisation f A F) : IsTopologicalRationalRealisation f A F := by
  obtain ⟨α, β, hα, hβ, hIso, hEq⟩ := h
  exact ⟨α, β, positiveSphereHomeomorph_of_isQuasiconformal α hα,
    positiveSphereHomeomorph_of_isQuasiconformal β hβ, hIso, hEq⟩

/-- Replace the topological markings of an existing rational realisation by
quasiconformal ones without changing the rational function. The relative
target isotopy lifts through the total regular covering, then extends over
the marked fibres. This argument needs no restriction on the number of marks. -/
theorem IsTopologicalRationalRealisation.toMarkedRationalRealisation
    {f : LocalMap Sphere} {A : Finset Sphere} {F : RatFunc ℂ}
    (h : IsTopologicalRationalRealisation f (A : Set Sphere) F)
    (hApprox : HasRelativeSphereQuasiconformalApproximation)
    (hf : Continuous f.map) (ho : IsOpenMap f.map)
    (hFull : (f.source : Set Sphere) = univ)
    (hSing : f.singularValues ⊆ (A : Set Sphere))
    (hForward : ∀ x : f.source, (x : Sphere) ∈ (A : Set Sphere) → f.map x ∈ A)
    {K : ℝ} (hK : 1 ≤ K) (hQC : IsLocallyKQCOn K f.totalize (regDomain f (A : Set Sphere)))
    (hDisc : ∀ x ∈ (f.source : Set Sphere), ∀ᶠ z in 𝓝[≠] x, f.totalize z ≠ f.totalize x) :
    IsMarkedRationalRealisation f (A : Set Sphere) F := by
  obtain ⟨α, β, hα, _, hIso, hEq⟩ := h
  obtain ⟨a, ha, haIso⟩ := hApprox A α hα
  have hReplace := haIso
  obtain ⟨Φ, hΦA, hΦ⟩ := haIso
  obtain ⟨Ψ, hΨA, hΨ⟩ := exists_lifted_isotopy_of_total_map hf hSing A.finite_toSet hFull
    (fun x => eventually_map_ne_of_totalize_ne x (hDisc x x.2)) Φ hΦA
  let b := Ψ.finalHomeomorph.trans β
  have hΨIso : IsotopicToIdRel (A : Set Sphere) Ψ.finalHomeomorph := by
    refine ⟨Ψ, fun t x hx => hΨA t x ?_, fun x => (Ψ.finalHomeomorph_apply x).symm⟩
    have hx' : x ∈ (f.source : Set Sphere) := hFull.symm ▸ mem_univ x
    rw [f.totalize_eq hx']
    exact hForward ⟨x, hx'⟩ hx
  have hbIso : IsotopicToIdRel (A : Set Sphere) (b.trans a.symm) := by
    have ht := (hΨIso.trans hIso).trans hReplace.symm
    exact ht.congr fun x => by
      change a.symm (α (α.symm (β (Ψ.finalHomeomorph x)))) = a.symm (β (Ψ.finalHomeomorph x))
      rw [α.apply_symm_apply]
  let Q : MeromorphicFunction Sphere := MeromorphicFunction.ratFuncEquiv F
  have hbEq (x : Sphere) : Q (b x) = a (f.totalize x) := by
    change MeromorphicFunction.ratFuncEquiv F (β (Ψ.finalHomeomorph x)) = _
    rw [hEq, AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply, hΨ, ← AmbientIsotopy.final_apply, hΦ]
    exact α.apply_symm_apply _
  have hHol : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (a ∘ f.totalize ∘ b.symm)
      (b '' (f.source : Set Sphere)) := by
    have he : (a ∘ f.totalize ∘ b.symm) = ⇑Q := by
      funext y
      have hy := hbEq (b.symm y)
      rw [b.apply_symm_apply] at hy
      exact hy.symm
    rw [he]
    exact Q.mdifferentiable.mdifferentiableOn
  let R : TopologicalHolomorphicRealisation f (A : Set Sphere) := ⟨Sphere, a, b, hbIso, hHol⟩
  let m : MarkedStructure Sphere := ⟨Sphere, a, ha⟩
  obtain ⟨n, hn⟩ := exists_isMarkedPullback A.finite_toSet.isClosed f hf hK hQC
    (fun x hx _ => eventually_regDomain_of_discrete_fibres hf A hx (hDisc x hx)) m
  have hEmpty : ((f.source : Set Sphere)ᶜ : Set Sphere).Countable := by
    rw [hFull, compl_univ]
    exact countable_empty
  have hSource := R.source_quasiconformal_of_markedPullback hf ho A.finite_toSet hSing hEmpty ha hn
  exact ⟨a, b, ha, hSource, hbIso, hbEq⟩

end Thurston
