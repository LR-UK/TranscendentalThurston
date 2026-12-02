module

public import Thurston.Teichmuller.ParabolicQuasiregularRepresentative
public import Thurston.Teichmuller.PlaneRegularDomain
public import Thurston.PartialMap.InfiniteFibreAvoidMarks

@[expose] public section

/-! # Marked dynamics of the quasiregular representative -/

open Set Filter Function Topology SurfaceDynamics
open scoped Manifold ContDiff
noncomputable section

namespace Thurston

local instance instChartedSpaceComplexOnePointParabolicRepresentativeData :
    ChartedSpace ℂ (OnePoint ℂ) := OnePoint.instChartedSpace
local notation "Sphere" => OnePoint ℂ

variable {S : Type*} [TopologicalSpace S] {f : LocalMap S} {e : S}

/-- The independent parabolic coordinates and the relative target
replacement give an isotopic quasiregular representative of the
original marked map. Its puncture is nonremovable, and a regular
component carries infinite degree. -/
theorem parabolic_representative_marked_dynamics
    (hfinite : f.postsingularSet.Finite) (ho : IsOpenMap f.map)
    (hsource : (f.source : Set S) = {e}ᶜ)
    {y : S} (hy : y ∈ f.regularValues)
    (hinf : ((f.source : Set S) ∩ f.totalize ⁻¹' {y}).Infinite)
    (φ ψ : S ≃ₜ Sphere) (hψ : ψ e = OnePoint.infty) {H : ℂ → Sphere}
    (hH : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) H)
    (heq : ∀ z : ℂ, H z = φ (f.totalize (ψ.symm z)))
    (a : Sphere ≃ₜ Sphere) {K : ℝ} (hQC : IsKQuasiconformal K a)
    (ha : IsotopicToIdRel (φ '' f.postsingularSet) (a.trans (φ.symm.trans ψ).symm)) :
    let α := φ.trans a
    let g := f.coordinateRepresentative α ψ
    let B := α '' f.postsingularSet
    IsotopicToIdRel f.postsingularSet (α.trans ψ.symm) ∧
    B = ψ '' f.postsingularSet ∧ g.postsingularSet = B ∧ B.Finite ∧
    Continuous g.map ∧ IsOpenMap g.map ∧ IsLocallyKQCOn K g.totalize (regDomain g B) ∧
    (∀ x ∈ (g.source : Set Sphere), ∀ᶠ z in 𝓝[≠] x, g.totalize z ≠ g.totalize x) ∧
    (g.source : Set Sphere) = {OnePoint.infty}ᶜ ∧
    (¬ ∃ L : Sphere, Tendsto g.totalize (𝓝[(g.source : Set Sphere)] OnePoint.infty) (𝓝 L)) ∧
    ∃ x₀ y' : Sphere, y' ∉ B ∧
      {x | x ∈ connectedComponentIn (regDomain g B) x₀ ∧ g.totalize x = y'}.Infinite := by
  intro α g B
  let A := f.postsingularSet
  obtain ⟨hIso, hSame⟩ := parabolic_replacement_isotopic φ ψ a ha
  have hB : B = ψ '' A := image_congr hSame
  have hBfin : B.Finite := hfinite.image α
  obtain ⟨hgc, hgo, hgloc, hgdisc⟩ :=
    localQC_of_parabolic_replacement hfinite f.singularValues_subset_postsingularSet hsource ho
      φ ψ hψ hH heq a hQC
  have hDom (x : S) : ψ x ∈ g.source ↔ x ∈ f.source := by
    change ψ.symm (ψ x) ∈ f.source ↔ x ∈ f.source
    rw [ψ.symm_apply_apply]
  have hMap (x : f.source) : g.map ⟨ψ (x : S), (hDom x).2 x.2⟩ = α (f.map x) := by
    change α (f.map ⟨ψ.symm (ψ x), _⟩) = α (f.map x)
    congr 2
    exact Subtype.ext (ψ.symm_apply_apply (x : S))
  have hPost : g.postsingularSet = B :=
    f.postsingularSet_eq_image_of_coordinate_change g α ψ hDom hMap hSame
  have hsphere : (g.source : Set Sphere) = {OnePoint.infty}ᶜ := by
    change ((f.coordinateRepresentative α ψ).source : Set Sphere) = _
    rw [f.coordinateRepresentative_source_eq_compl_singleton α ψ hsource, hψ]
  have hreg : α y ∈ g.regularValues := by
    have h := f.singularValues_eq_image_of_coordinate_change g α ψ hDom hMap
    by_contra hNot
    have hmem : α y ∈ g.singularValues := hNot
    rw [h, α.injective.mem_set_image] at hmem
    exact hmem hy
  have hInf : ((g.source : Set Sphere) ∩ g.totalize ⁻¹' {α y}).Infinite := by
    apply (hinf.image ψ.injective.injOn).mono
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨(hDom x).2 hx.1, ?_⟩
    change g.totalize (ψ x) = α y
    rw [f.coordinateRepresentative_totalize_apply α ψ hx.1,
      show f.totalize x = y from hx.2]
  have hNoIso (z : Sphere) : NeBot (𝓝[≠] z) := perfectSpace_iff_forall_not_isolated.1 inferInstance z
  have hNoLimit := g.no_puncture_limit_of_infinite_regular_fibre hgc hsphere hgdisc hreg
    (hNoIso (α y)) hInf
  obtain ⟨z, -, hzB, hzInf⟩ := g.exists_infinite_regular_fibre_avoiding hreg (hNoIso (α y)) hInf hBfin
  obtain ⟨x₀, hx₀⟩ := exists_infinite_regular_component_fibre_of_plane
    hsphere hgdisc hBfin.countable hzB hzInf
  exact ⟨hIso, hB, hPost, hBfin, hgc, hgo, hgloc, hgdisc, hsphere, hNoLimit, x₀, z, hzB, hx₀⟩

end Thurston
