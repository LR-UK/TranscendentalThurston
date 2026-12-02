module

public import Thurston.Teichmuller.TwoMarkedQCIsotopy
public import Thurston.Teichmuller.QCCalculus
public import Thurston.Obstruction.TwoMarkedSpherePower

@[expose] public section

/-! # The relative isotopy theorem for two marked points on the sphere -/

open Set Function Topology LiZhongQC
open scoped Manifold ContDiff
noncomputable section
namespace Thurston

local instance sphereTwoMarkQCIsotopyChartedSpace : ChartedSpace ℂ (OnePoint ℂ) :=
  OnePoint.instChartedSpace

local notation "Sphere" => OnePoint ℂ

/-- A quasiconformal sphere homeomorphism fixing zero and infinity is
isotopic to the identity relative to both points. The finite chart
gives the plane homeomorphism to which normalized QC isotopy applies. -/
theorem isIsotopicToIdRel_of_qc_fixes_sphere_ends
    (a : Sphere ≃ₜ Sphere) (ha : IsQuasiconformal a)
    (ha₀ : a (0 : ℂ) = (0 : ℂ)) (haInf : a OnePoint.infty = OnePoint.infty) :
    IsotopicToIdRel sphereEnds a := by
  let E : OpenPartialHomeomorph Sphere ℂ := OnePoint.affineChart
  have hE : E.source = {OnePoint.infty}ᶜ := OnePoint.affineChart_source
  have hT : E.target = univ := OnePoint.affineChart_target
  have hSource (x : Sphere) : a x ∈ E.source ↔ x ∈ E.source := by
    rw [hE]
    change a x ≠ OnePoint.infty ↔ x ≠ OnePoint.infty
    exact (show a x ≠ OnePoint.infty ↔ a x ≠ a OnePoint.infty by rw [haInf]).trans
      a.injective.ne_iff
  let a' : E.source ≃ₜ E.source := a.subtype (fun x => (hSource x).symm)
  let τ := (Homeomorph.Set.univ ℂ).symm.trans (Homeomorph.setCongr hT.symm)
  let G := (((τ.trans E.toHomeomorphSourceTarget.symm).trans a').trans
    E.toHomeomorphSourceTarget).trans τ.symm
  have hG (z : ℂ) : G z = E (a (z : Sphere)) := by
    change E (a (E.symm z)) = _
    rw [OnePoint.affineChart_symm_apply]
  have hG₀ : G 0 = 0 := by
    rw [hG, ha₀]
    exact OnePoint.affineChart_coe 0
  obtain ⟨K, hK⟩ := ha
  have hMax : E ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 Sphere := OnePoint.affineChart_mem_maximalAtlas
  have hqc := isKQC_chartExpr hK hMax hMax
  have hDom : chartDomain E E a = univ := by
    apply eq_univ_of_forall
    intro z
    apply And.intro
    · rw [hT]
      exact mem_univ _
    · change a (E.symm z) ∈ E.source
      rw [hSource]
      exact E.map_target (hT.symm ▸ mem_univ _)
  have hExpr : chartExpr E E a = G := by
    funext z
    rw [hG]
    change E (a (E.symm z)) = _
    rw [OnePoint.affineChart_symm_apply]
  rw [hDom, hExpr] at hqc
  have hIso := isIsotopicToIdRel_onePointCongr_of_planeQC G hqc hG₀
  have hSet : sphereEnds = {OnePoint.infty, ((0 : ℂ) : Sphere)} := by
    ext x
    simp [sphereEnds, or_comm]
  rw [hSet]
  refine hIso.congr fun z => ?_
  induction z using OnePoint.rec with
  | infty => exact haInf.symm
  | coe z =>
      change ((G z : ℂ) : Sphere) = a (z : Sphere)
      rw [hG]
      have hAz : a (z : Sphere) ∈ E.source :=
        (hSource _).2 (hE.symm ▸ OnePoint.coe_ne_infty z)
      exact (OnePoint.affineChart_symm_apply (E (a (z : Sphere)))).symm.trans (E.left_inv hAz)

end Thurston