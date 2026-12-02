module

public import Thurston.Topology.SphereIsotopyAtEnd

@[expose] public section

/-! # Alexander isotopies from a compactly supported local restriction -/

open Set Topology TauCeti
noncomputable section
namespace Thurston

/-- A plane homeomorphism fixing zero is isotopic to the identity relative
to zero and infinity if it agrees near zero with a compactly supported
plane homeomorphism. The two isotopies are Alexander isotopies centred at
the two different ends. -/
theorem isIsotopicToIdRel_twoEnds_of_compact_agreement
    (f k : ℂ ≃ₜ ℂ) (hf : f 0 = 0) {r R : ℝ} (hr : 0 < r) (hR : 0 ≤ R)
    (hLocal : ∀ z : ℂ, ‖z‖ < r → f z = k z)
    (hOutside : ∀ z : ℂ, R ≤ ‖z‖ → k z = z) :
    IsotopicToIdRel ({OnePoint.infty, ((0 : ℂ) : OnePoint ℂ)} : Set (OnePoint ℂ))
      f.onePointCongr := by
  let B : Set (OnePoint ℂ) := {OnePoint.infty, ((0 : ℂ) : OnePoint ℂ)}
  let h := f.onePointCongr.trans k.onePointCongr.symm
  have hk : k 0 = 0 := (hLocal 0 (by simpa using hr)).symm.trans hf
  have hK := isIsotopicToIdRel_onePointCongr_of_fixed_outside_ball k hk hR hOutside
  have hInfty : h OnePoint.infty = OnePoint.infty := by
    change k.onePointCongr.symm (k.onePointCongr OnePoint.infty) = OnePoint.infty
    exact k.onePointCongr.symm_apply_apply _
  have hAgree (z : ℂ) (hz : ‖z‖ < r) : h (z : OnePoint ℂ) = (z : OnePoint ℂ) := by
    have he : f.onePointCongr (z : OnePoint ℂ) = k.onePointCongr (z : OnePoint ℂ) :=
      congrArg (fun w : ℂ => (w : OnePoint ℂ)) (hLocal z hz)
    change k.onePointCongr.symm (f.onePointCongr (z : OnePoint ℂ)) = (z : OnePoint ℂ)
    rw [he, k.onePointCongr.symm_apply_apply]
  have hH : IsotopicToIdRel B h := isIsotopicToIdRel_of_eq_near_zero h hInfty hr hAgree
  apply (hH.trans hK).congr
  intro z
  exact k.onePointCongr.apply_symm_apply (f.onePointCongr z)

end Thurston
