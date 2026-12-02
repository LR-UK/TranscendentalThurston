module

public import Thurston.Topology.InfinitePuncturedPlaneCover
public import Thurston.Teichmuller.PlaneRegularDomain
public import Thurston.Obstruction.TwoMarkedSpherePower
public import Thurston.Topology.GenusOfSphereFilling
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Automorphism

@[expose] public section

/-! # Sphere markings for an infinite-degree map with parabolic source -/

open Set Filter Function Topology SurfaceDynamics
open scoped Manifold ContDiff
noncomputable section

namespace Thurston

local instance instChartedSpaceComplexOnePointSmallMarkedCover :
    ChartedSpace ℂ (OnePoint ℂ) := OnePoint.instChartedSpace
local notation "Sphere" => OnePoint ℂ
local notation "sphereInfinity" => (OnePoint.infty : Sphere)

/-- A nonempty connected covering of a simply connected target is
injective. A based section lifts the identity, and uniqueness shows
that the section is an inverse on the covering space. -/
theorem injective_covering_of_simply_connected_base {E X : Type*}
    [TopologicalSpace E] [PreconnectedSpace E] [Nonempty E]
    [TopologicalSpace X] [LocallyPathConnectedSpace X] [SimplyConnectedSpace X]
    {p : E → X} (hp : IsCoveringMap p) : Injective p := by
  let e : E := Classical.choice inferInstance
  obtain ⟨s, ⟨hs, hsp⟩, -⟩ := hp.existsUnique_continuousMap_lifts
    (ContinuousMap.id X) (p e) e rfl
  have heq : s ∘ p = id := by
    apply hp.eq_of_comp_eq (s.continuous.comp hp.continuous) continuous_id _ e hs
    rw [← Function.comp_assoc, hsp]
    rfl
  exact Function.LeftInverse.injective (congrFun heq)

/-- The affine chart identifies the standard plane with the sphere
minus its point at infinity. -/
def sphereAffineHomeomorph : ℂ ≃ₜ ↥({sphereInfinity}ᶜ : Set Sphere) :=
  (((Homeomorph.Set.univ ℂ).symm.trans
    (Homeomorph.setCongr OnePoint.affineChart_target.symm)).trans
    OnePoint.affineChart.symm.toHomeomorphSourceTarget).trans
    (Homeomorph.setCongr OnePoint.affineChart_source)

@[simp] theorem coe_sphereAffineHomeomorph (z : ℂ) :
    (sphereAffineHomeomorph z : Sphere) = (z : Sphere) := OnePoint.affineChart_symm_apply z

/-- A sphere automorphism sends a prescribed distinct pair to zero
and infinity. -/
theorem exists_sphere_coords_zero_infty {a b : Sphere} (hab : a ≠ b) :
    ∃ e : Sphere ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Sphere, e a = (0 : ℂ) ∧ e b = sphereInfinity := by
  obtain ⟨c, hc⟩ := ((Set.toFinite ({a, b} : Set Sphere)).infinite_compl).nonempty
  have hca : c ≠ a := fun h => hc (by simp [h])
  have hcb : c ≠ b := fun h => hc (by simp [h])
  obtain ⟨e, ⟨he₁, -, he₂⟩, -⟩ := Diffeomorph.existsUnique_apply_eq_zero_one_infty
    (Diffeomorph.refl 𝓘(ℂ) Sphere ω) (by simp) hca.symm hab hcb
  exact ⟨e, he₁, he₂⟩

/-- The open regular domain is a genuine covering of the punctured
target, with its totalized map read on the source. -/
theorem isCoveringMap_regularDomain_endpoint {X : Type*} [TopologicalSpace X] [T2Space X]
    (g : LocalMap X) {B : Set X} (hSing : g.singularValues ⊆ B) :
    IsCoveringMap (fun z : regDomain g B => (⟨g.totalize z, z.2.2⟩ : (Bᶜ : Set X))) := by
  let e := regularDomainHomeomorph g B
  have hEq : (fun z : regDomain g B => (⟨g.totalize z, z.2.2⟩ : (Bᶜ : Set X))) =
      Bᶜ.restrictPreimage g.map ∘ e := by
    funext z
    apply Subtype.ext
    exact g.totalize_eq z.2.1
  rw [hEq]
  exact (g.isCoveringMap_restrictPreimage_compl_marks hSing).comp_homeomorph e

/-- At most one marked point gives a simply connected regular target.
An infinite fibre in a connected source cover excludes this case. -/
theorem two_le_card_of_sphere_infinite_regular_cover {g : LocalMap Sphere}
    (hsource : (g.source : Set Sphere) = {sphereInfinity}ᶜ) (B : Finset Sphere)
    (hs : g.singularValues ⊆ (B : Set Sphere))
    (hd : ∀ x ∈ (g.source : Set Sphere), ∀ᶠ z in 𝓝[≠] x, g.totalize z ≠ g.totalize x)
    {y : Sphere} (hy : y ∉ B)
    (hInf : ((g.source : Set Sphere) ∩ g.totalize ⁻¹' {y}).Infinite) : 2 ≤ B.card := by
  classical
  let V := regDomain g (B : Set Sphere)
  let p (z : V) : ((B : Set Sphere)ᶜ : Set Sphere) := ⟨g.totalize z, z.2.2⟩
  let y₀ : ((B : Set Sphere)ᶜ : Set Sphere) := ⟨y, hy⟩
  have hCov : IsCoveringMap p := isCoveringMap_regularDomain_endpoint g hs
  have hV := isPathConnected_regDomain_of_plane hsource hd B.finite_toSet.countable
  letI : PathConnectedSpace V := isPathConnected_iff_pathConnectedSpace.1 hV
  have hPi : (p ⁻¹' {y₀}).Infinite := by
    have hMaps (z : ↥((g.source : Set Sphere) ∩ g.totalize ⁻¹' {y})) : (z : Sphere) ∈ V :=
      ⟨z.2.1, fun hz => hy (show y ∈ B from z.2.2 ▸ hz)⟩
    let e : ↥((g.source : Set Sphere) ∩ g.totalize ⁻¹' {y}) → (p ⁻¹' {y₀}) :=
      fun z => ⟨⟨z, hMaps z⟩, Subtype.ext z.2.2⟩
    letI := hInf.to_subtype
    exact Set.infinite_coe_iff.1 (Infinite.of_injective e fun _ _ hz =>
      Subtype.ext (congrArg (fun u : (p ⁻¹' {y₀}) => ((u : V) : Sphere)) hz))
  by_contra! hn
  have hSmall : B.card = 0 ∨ B.card = 1 := by omega
  letI : LocallyPathConnectedSpace ↥((B : Set Sphere)ᶜ) :=
    B.finite_toSet.isClosed.isOpen_compl.locallyPathConnectedSpace
  have hSC : SimplyConnectedSpace ↥((B : Set Sphere)ᶜ) := by
    rcases hSmall with hEmpty | hOne
    · have hB := Finset.card_eq_zero.1 hEmpty
      subst B
      let e := onePointEquivSphereOfFinrankEq (ι := Fin 3) (V := ℂ) (by simp [Complex.finrank_real_complex])
      letI : SimplyConnectedSpace Sphere := e.toHomotopyEquiv.simplyConnectedSpace
      let j : ↥((↑(∅ : Finset Sphere) : Set Sphere)ᶜ) ≃ₜ Sphere :=
        (Homeomorph.setCongr (by simp)).trans (Homeomorph.Set.univ Sphere)
      exact j.toHomotopyEquiv.simplyConnectedSpace
    · obtain ⟨b, rfl⟩ := Finset.card_eq_one.1 hOne
      obtain ⟨a, ha⟩ := exists_ne b
      obtain ⟨e, -, he⟩ := exists_sphere_coords_zero_infty ha
      let j : ↥((↑({b} : Finset Sphere) : Set Sphere)ᶜ) ≃ₜ ↥({sphereInfinity}ᶜ : Set Sphere) :=
        e.toHomeomorph.subtype (fun z => by
          simp only [Finset.coe_singleton, mem_compl_iff, mem_singleton_iff, ← he]
          change ¬ z = b ↔ ¬ e z = e b
          exact not_congr ⟨fun h => congrArg e h, fun h => e.injective h⟩)
      exact (j.trans sphereAffineHomeomorph.symm).toHomotopyEquiv.simplyConnectedSpace
  letI := hSC
  have hInj := injective_covering_of_simply_connected_base hCov
  obtain ⟨x, hx, z, hz, hne⟩ := hPi.nontrivial
  exact hne (hInj (hx.trans hz.symm))

end Thurston

