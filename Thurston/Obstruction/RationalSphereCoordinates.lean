module

public import Thurston.Obstruction.TotalSphereModel
public import Thurston.Obstruction.MarkedSphereRamification

@[expose] public section

/-! # Independent quasiconformal coordinates for a total sphere map -/

open Set Function Topology SurfaceDynamics LiZhongQC TauCeti TauCeti.RiemannSurface
open scoped Manifold ContDiff
noncomputable section
namespace Thurston

local instance instChartedSpaceComplexOnePointRationalSphereCoordinates :
    ChartedSpace ℂ (OnePoint ℂ) := OnePoint.instChartedSpace
local notation "Sphere" => OnePoint ℂ

section Straightening

variable {S : Type} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {f : LocalMap S}

/-- A straightened total sphere map has independent quasiconformal
coordinates and a finite holomorphic model, even for two marks. -/
theorem exists_qc_sphere_coordinates_of_total_straightening
    (hg : HasGenus S 0) (hFull : (f.source : Set S) = univ)
    (hVal : ∃ x y, f.totalize x ≠ f.totalize y) (hInj : ¬ Injective f.totalize)
    (m : MarkedStructure S) (hm : IsMarkedPullback f (MarkedStructure.base S) m) :
    ∃ (α β : S ≃ₜ Sphere) (G : FiniteHolomorphicMap Sphere Sphere),
      IsQuasiconformal α ∧ IsQuasiconformal β ∧
        (∀ x, G (β x) = α (f.totalize x)) ∧ 2 ≤ degree G := by
  have : T2Space m.carrier := m.marking.t2Space
  have : ConnectedSpace m.carrier := m.marking.surjective.connectedSpace m.marking.continuous
  have : CompactSpace m.carrier := m.marking.compactSpace
  have hg' : HasGenus m.carrier 0 := hasGenus_of_homeomorph hg (X := LZBridge.closedRS m.carrier) m.marking
  obtain ⟨C⟩ := exists_biholomorphic_sphere_of_hasGenus_zero hg
  obtain ⟨D⟩ := exists_biholomorphic_sphere_of_hasGenus_zero hg'
  let α := C.toHomeomorph
  let β := m.marking.trans D.toHomeomorph
  let H := f.totalize ∘ m.marking.symm
  let F := C ∘ H ∘ D.symm
  have hH : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) H := by
    have h := hm.1
    change MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) H (m.marking '' (f.source : Set S)) at h
    rwa [hFull, Set.image_univ_of_surjective m.marking.surjective, mdifferentiableOn_univ] at h
  have hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F :=
    (C.contMDiff.mdifferentiable (by simp)).comp (hH.comp (D.symm.contMDiff.mdifferentiable (by simp)))
  have hRead (x : S) : F (β x) = α (f.totalize x) := by
    change C (f.totalize (m.marking.symm (D.symm (D (m.marking x))))) = _
    rw [D.symm_apply_apply, m.marking.symm_apply_apply]
    rfl
  obtain ⟨x, y, hxy⟩ := hVal
  have hFne : ∃ u v, F u ≠ F v := ⟨β x, β y, by rw [hRead, hRead]; exact α.injective.ne hxy⟩
  let G := FiniteHolomorphicMap.ofMDifferentiable hF hFne
  have hG (x : S) : G (β x) = α (f.totalize x) := by
    change (FiniteHolomorphicMap.ofMDifferentiable hF hFne) (β x) = _
    rw [FiniteHolomorphicMap.coe_ofMDifferentiable]
    exact hRead x
  refine ⟨α, β, G, ⟨1, isKQuasiconformal_one_of_biholomorph C⟩,
    m.isQuasiconformal.trans ⟨1, isKQuasiconformal_one_of_biholomorph D⟩, hG, ?_⟩
  by_contra! hh
  have hDeg : degree G = 1 := by have := degree_pos G; omega
  let E := biholomorphOfDegreeEqOne G hDeg
  apply hInj
  intro a b hab
  apply β.injective
  apply E.injective
  change biholomorphOfDegreeEqOne G hDeg (β a) = biholomorphOfDegreeEqOne G hDeg (β b)
  simp only [biholomorphOfDegreeEqOne_toFun, hG, hab]

end Straightening

variable {S : Type*} [TopologicalSpace S] {f : S → S} {e : S → ℕ}
  {α β : S ≃ₜ Sphere} {G : FiniteHolomorphicMap Sphere Sphere} {A : Finset S}

/-- The target coordinate sends every branch value into the image
of the marks if all topological branch values are marked. -/
theorem branchValues_subset_of_marked_sphere_coordinates
    (hLocal : ∀ x, IsLocalPowerAt f x (e x)) (hBranch : ∀ x, 1 < e x → f x ∈ A)
    (hEq : ∀ x, G (β x) = α (f x)) :
    G.branchValues ⊆ α '' (A : Set S) := by
  intro y hy
  obtain ⟨v, hv, hm⟩ := (G.mem_branchValues_iff y).mp hy
  obtain ⟨x, rfl⟩ := β.surjective v
  have he := localMultiplicity_eq_of_marked_localPower α β G hEq (hLocal x)
  rw [he] at hm
  exact ⟨f x, hBranch x hm, (hEq x).symm.trans hv⟩

/-- The degree read in independent coordinates is the original
fibre cardinality at any value outside the marks. -/
theorem degree_eq_ncard_preimage_of_marked_sphere_coordinates
    (hLocal : ∀ x, IsLocalPowerAt f x (e x)) (hBranch : ∀ x, 1 < e x → f x ∈ A)
    (hEq : ∀ x, G (β x) = α (f x)) {y : S} (hy : y ∉ A) :
    degree G = (f ⁻¹' {y}).ncard := by
  have hNo : α y ∉ G.branchValues := fun hh =>
    hy (α.injective.mem_set_image.mp (branchValues_subset_of_marked_sphere_coordinates hLocal hBranch hEq hh))
  have hRead : G ⁻¹' {α y} = β '' (f ⁻¹' {y}) := by
    ext z
    obtain ⟨x, rfl⟩ := β.surjective z
    simp only [mem_preimage, mem_singleton_iff, hEq, α.injective.eq_iff, β.injective.mem_set_image]
  have hc := (G.card_fiber_eq_degree_iff (α y)).mpr hNo
  rw [← Set.ncard_eq_toFinset_card _ (G.finite_fiber (α y)), hRead,
    Set.ncard_image_of_injective _ β.injective] at hc
  exact hc.symm

end Thurston

