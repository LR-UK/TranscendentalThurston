module

public import Thurston.Obstruction.SphereTwoMarksExclusion
public import Thurston.Obstruction.ParabolicRepresentativeData

@[expose] public section

/-! # Nonexceptionality from the actual parabolic factorisation -/

open Set Filter Function Topology SurfaceDynamics LiZhongQC
open scoped Manifold ContDiff
noncomputable section

namespace Thurston

local instance instChartedSpaceComplexOnePointParabolicNonexceptional :
    ChartedSpace ℂ (OnePoint ℂ) := OnePoint.instChartedSpace
local notation "Sphere" => OnePoint ℂ

/-- The finite postsingular set has at least three points. This is
proved in the independent holomorphic coordinates before any
relative change to a quasiregular representative. -/
theorem postsingular_card_ge_three_of_parabolic_factorisation
    {f : LocalMap Sphere} {e : Sphere} (hF : f.postsingularSet.Finite)
    (ho : IsOpenMap f.map) (hSource : (f.source : Set Sphere) = {e}ᶜ)
    {y : Sphere} (hy : y ∈ f.regularValues)
    (hInf : ((f.source : Set Sphere) ∩ f.totalize ⁻¹' {y}).Infinite)
    (φ ψ : Sphere ≃ₜ Sphere) (hψ : ψ e = OnePoint.infty) {H : ℂ → Sphere}
    (hH : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) H)
    (hEq : ∀ z : ℂ, H z = φ (f.totalize (ψ.symm z))) : 3 ≤ hF.toFinset.card := by
  classical
  let g := f.coordinateRepresentative φ ψ
  let B := hF.toFinset.image φ
  let C := hF.toFinset.image ψ
  have hB : (B : Set Sphere) = φ '' f.postsingularSet := by
    rw [show (B : Set Sphere) = φ '' (hF.toFinset : Set Sphere) from Finset.coe_image]
    rw [hF.coe_toFinset]
  have hC : (C : Set Sphere) = ψ '' f.postsingularSet := by
    rw [show (C : Set Sphere) = ψ '' (hF.toFinset : Set Sphere) from Finset.coe_image]
    rw [hF.coe_toFinset]
  have hBcard : B.card = hF.toFinset.card := Finset.card_image_of_injective _ φ.injective
  have hCcard : C.card = B.card := (Finset.card_image_of_injective _ ψ.injective).trans hBcard.symm
  have hSrc : (g.source : Set Sphere) = {OnePoint.infty}ᶜ := by
    change ((f.coordinateRepresentative φ ψ).source : Set Sphere) = _
    rw [f.coordinateRepresentative_source_eq_compl_singleton φ ψ hSource, hψ]
  have hDom (x : Sphere) : ψ x ∈ g.source ↔ x ∈ f.source := by
    change ψ.symm (ψ x) ∈ f.source ↔ x ∈ f.source
    rw [ψ.symm_apply_apply]
  have hMap (x : f.source) :
      g.map ⟨ψ (x : Sphere), (hDom x).2 x.2⟩ = φ (f.map x) := by
    rw [← g.totalize_eq ((hDom x).2 x.2), f.coordinateRepresentative_totalize_apply φ ψ x.2,
      f.totalize_eq x.2]
  have hSing : g.singularValues ⊆ (B : Set Sphere) := by
    rw [hB, f.singularValues_eq_image_of_coordinate_change g φ ψ hDom hMap]
    exact image_mono f.singularValues_subset_postsingularSet
  have hForward (x : Sphere) (hx : x ∈ (C : Set Sphere)) (hd : x ∈ (g.source : Set Sphere)) :
      g.totalize x ∈ (B : Set Sphere) := by
    rw [hC] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    have hzs := (hDom z).1 hd
    rw [hB, f.coordinateRepresentative_totalize_apply φ ψ hzs, f.totalize_eq hzs]
    exact mem_image_of_mem _ (f.map_mem_postsingularSet ⟨z, hzs⟩ hz)
  have hHol := coordinateRepresentative_holomorphic_of_parabolic_expression hSource φ ψ hψ hH hEq
  have hGcont : Continuous g.map := by
    apply ((continuousOn_iff_continuous_domRestrict).1 hHol.continuousOn).congr
    intro x
    exact g.totalize_eq x.2
  have hGo := f.isOpenMap_coordinateRepresentative φ ψ ho
  have hNoIso (z : Sphere) : NeBot (𝓝[≠] z) := perfectSpace_iff_forall_not_isolated.1 inferInstance z
  have hDisc (x : Sphere) (hx : x ∈ (g.source : Set Sphere)) :
      ∀ᶠ z in 𝓝[≠] x, g.totalize z ≠ g.totalize x :=
    eventually_ne_of_open_holomorphic g.source.isOpen
      (fun z hz => (hHol z hz).mdifferentiableAt (g.source.isOpen.mem_nhds hz))
      (fun _ hW hsub => LocalMap.isOpen_image_totalize_of_subset g hGo hW hsub) hNoIso hx
  obtain ⟨w, -, hw, hwi⟩ := f.exists_infinite_regular_fibre_avoiding hy (hNoIso y) hInf hF
  have hwB : φ w ∉ B := by
    change φ w ∉ (B : Set Sphere)
    rwa [hB, φ.injective.mem_set_image]
  have hInf' : ((g.source : Set Sphere) ∩ g.totalize ⁻¹' {φ w}).Infinite := by
    apply (hwi.image ψ.injective.injOn).mono
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨(hDom z).2 hz.1, ?_⟩
    change g.totalize (ψ z) = φ w
    rw [f.coordinateRepresentative_totalize_apply φ ψ hz.1, show f.totalize z = w from hz.2]
  rw [← hBcard]
  exact three_le_card_of_parabolic_source_cover hSrc hGcont hHol B C hCcard hSing hForward hDisc hwB hInf'

end Thurston

