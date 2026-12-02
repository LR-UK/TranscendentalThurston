module

public import Thurston.Topology.SupportedSphereIsotopy
public import TauCeti.Topology.Compactification.OnePoint.UnitCircleInversion

@[expose] public section

/-! # An isotopy fixing both ends from local agreement at zero -/

open Set Topology TauCeti unitInterval Complex ComplexConjugate

noncomputable section
namespace Thurston

/-- Transport a relative isotopy by a homeomorphism. -/
theorem IsotopicToIdRel.conj_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {h : X ≃ₜ X} (hh : IsotopicToIdRel A h) (e : X ≃ₜ Y) :
    IsotopicToIdRel (e '' A) ((e.symm.trans h).trans e) := by
  obtain ⟨Φ, hΦA, hΦ⟩ := hh
  let E := (Homeomorph.refl I).prodCongr e
  let T := (E.symm.trans Φ.totalHomeomorph).trans E
  let Ψ : AmbientIsotopy Y :=
    { toFun := fun p => e (Φ.toContinuousMap (p.1, e.symm p.2))
      continuous_toFun := e.continuous.comp (Φ.toContinuousMap.continuous.comp E.symm.continuous)
      isHomeomorph_total' := by
        convert T.isHomeomorph using 1
        funext p
        simp [T, E, Prod.map, AmbientIsotopy.totalHomeomorph_apply]
      map_zero_left' := fun z => by rw [Φ.map_zero_left, Homeomorph.apply_symm_apply] }
  refine ⟨Ψ, ?_, ?_⟩
  · rintro t y ⟨x, hx, rfl⟩
    change e (Φ.toContinuousMap (t, e.symm (e x))) = e x
    rw [Homeomorph.symm_apply_apply, hΦA t x hx]
  · intro y
    rw [Ψ.final_apply]
    change e (Φ.toContinuousMap (1, e.symm y)) = e (h (e.symm y))
    rw [← Φ.final_apply, hΦ]

/-- A sphere homeomorphism fixing infinity and agreeing with the identity
near zero is isotopic to the identity relative to both ends. -/
theorem isIsotopicToIdRel_of_eq_near_zero
    (h : OnePoint ℂ ≃ₜ OnePoint ℂ) (hinfty : h OnePoint.infty = OnePoint.infty)
    {r : ℝ} (hr : 0 < r)
    (hlocal : ∀ z : ℂ, ‖z‖ < r → h (z : OnePoint ℂ) = (z : OnePoint ℂ)) :
    IsotopicToIdRel ({OnePoint.infty, ((0 : ℂ) : OnePoint ℂ)} : Set (OnePoint ℂ)) h := by
  let J := OnePoint.unitCircleInversion
  let A : Set (OnePoint ℂ) := {OnePoint.infty, ((0 : ℂ) : OnePoint ℂ)}
  let g := (J.trans h).trans J.symm
  have hzero : h ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := hlocal 0 (by simpa using hr)
  have hJinfty : J OnePoint.infty = ((0 : ℂ) : OnePoint ℂ) := OnePoint.unitCircleInversion_infty
  have hJzero : J ((0 : ℂ) : OnePoint ℂ) = OnePoint.infty := OnePoint.unitCircleInversion_zero
  have hginfty : g OnePoint.infty = OnePoint.infty := by
    change J.symm (h (J OnePoint.infty)) = _
    rw [hJinfty, hzero, ← hJinfty, Homeomorph.symm_apply_apply]
  have hgzero : g ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
    change J.symm (h (J ((0 : ℂ) : OnePoint ℂ))) = _
    rw [hJzero, hinfty, ← hJzero, Homeomorph.symm_apply_apply]
  obtain ⟨f, hf⟩ := exists_planeHomeomorph_of_fixes_infty g hginfty
  have hfg (z : ℂ) : (f z : OnePoint ℂ) = g (z : OnePoint ℂ) :=
    congrArg (fun k : OnePoint ℂ ≃ₜ OnePoint ℂ => k (z : OnePoint ℂ)) hf
  have hfzero : f 0 = 0 := OnePoint.coe_injective ((hfg 0).trans hgzero)
  let R := 2 / r
  have hR : 0 < R := div_pos (by norm_num) hr
  have hfixed (z : ℂ) (hz : R ≤ ‖z‖) : f z = z := by
    have hn : 0 < ‖z‖ := hR.trans_le hz
    have hz₀ : z ≠ 0 := norm_pos_iff.1 hn
    have hw : ‖(conj z)⁻¹‖ < r := by
      rw [norm_inv, Complex.norm_conj, ← one_div, div_lt_iff₀ hn]
      have hb := (div_le_iff₀ hr).1 hz
      linarith
    apply OnePoint.coe_injective
    rw [hfg]
    change J.symm (h (J (z : OnePoint ℂ))) = (z : OnePoint ℂ)
    have he : J (z : OnePoint ℂ) = (((conj z)⁻¹ : ℂ) : OnePoint ℂ) :=
      OnePoint.unitCircleInversion_coe hz₀
    rw [he, hlocal _ hw, ← he, Homeomorph.symm_apply_apply]
  have hg : IsotopicToIdRel A g := hf ▸
    isIsotopicToIdRel_onePointCongr_of_fixed_outside_ball f hfzero hR.le hfixed
  have hA : J '' A = A := by
    rw [show A = {OnePoint.infty, ((0 : ℂ) : OnePoint ℂ)} from rfl,
      Set.image_insert_eq, Set.image_singleton, hJinfty, hJzero, Set.pair_comm]
  have hg' := hA ▸ hg.conj_image J
  apply hg'.congr
  intro z
  change J (J.symm (h (J (J.symm z)))) = h z
  simp only [Homeomorph.apply_symm_apply]

end Thurston

