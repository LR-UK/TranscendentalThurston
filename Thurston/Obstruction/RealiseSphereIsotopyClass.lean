module

public import Thurston.Topology.SphereDiffeomorphismTracks
public import Thurston.Teichmuller.PositiveDiffeomorphQC
public import Thurston.Obstruction.TopologicalRationalMarkings

@[expose] public section

/-! # Quasiconformal realisation of sphere isotopy classes -/

open Set Function Topology TauCeti unitInterval
open scoped ContDiff Manifold TauCeti.ComplexManifold TauCeti.DiffeomorphWeakWhitney
noncomputable section
namespace Thurston

local instance sphereIsotopyClassRealisationChartedSpace : ChartedSpace ℂ (OnePoint ℂ) :=
  OnePoint.instChartedSpace

local notation "Sphere" => OnePoint ℂ
local notation "SphereDiff" => Sphere ≃ₘ^1⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Sphere

/-- A continuous path of real diffeomorphisms starting at the identity
defines an ambient isotopy. The Whitney topology gives continuity of
evaluation for the forward and inverse families. -/
private def ambientIsotopyOfDiffeomorphPath (L : C(I, SphereDiff)) (h0 : L 0 = 1) :
    AmbientIsotopy Sphere := by
  let H : I × Sphere ≃ₜ I × Sphere :=
    { toFun := fun p => (p.1, L p.1 p.2)
      invFun := fun p => (p.1, (L p.1)⁻¹ p.2)
      left_inv := fun p => Prod.ext rfl ((L p.1).symm_apply_apply p.2)
      right_inv := fun p => Prod.ext rfl ((L p.1).apply_symm_apply p.2)
      continuous_toFun := continuous_fst.prodMk
        (ContinuousEval.continuous_eval.comp
          ((L.continuous.comp continuous_fst).prodMk continuous_snd))
      continuous_invFun := continuous_fst.prodMk
        (ContinuousEval.continuous_eval.comp
          (((L.continuous.comp continuous_fst).inv).prodMk continuous_snd)) }
  exact
    { toFun := fun p => L p.1 p.2
      continuous_toFun := continuous_snd.comp H.continuous
      isHomeomorph_total' := H.isHomeomorph
      map_zero_left' := fun x => by rw [h0]; rfl }

/-- A positive topological sphere homeomorphism isotopic to the identity
without markings has a quasiconformal representative in its isotopy
class relative to any prescribed finite set. The diffeomorphism path
tracks the marks throughout the original ambient isotopy. -/
theorem exists_quasiconformal_realisation_of_sphere_isotopy_class
    (A : Finset Sphere) (α : Sphere ≃ₜ Sphere)
    (hα : IsotopicToIdRel (∅ : Set Sphere) α) :
    ∃ a : Sphere ≃ₜ Sphere, IsQuasiconformal a ∧
      IsotopicToIdRel (A : Set Sphere) (a.trans α.symm) := by
  obtain ⟨Φ, _, hΦ⟩ := hα
  obtain ⟨L, h0, hPos, hMarks⟩ := exists_diffeomorph_path_matching_finite_ambientIsotopy A Φ
  let Ψ := ambientIsotopyOfDiffeomorphPath L h0
  let a := (L 1).toHomeomorph
  have hLocal (t : I) (x : Sphere) : Ψ.toContinuousMap (t, x) = L t x := rfl
  have hEnd (x : Sphere) : Ψ.final x = a x := by
    simpa only [AmbientIsotopy.final_apply, a, Diffeomorph.coe_toHomeomorph] using hLocal 1 x
  have hInv (y : Sphere) : Φ.symm.final y = α.symm y := by
    have he := Φ.symm_final_final (α.symm y)
    rwa [hΦ, α.apply_symm_apply] at he
  have hQC : IsQuasiconformal a := by
    have h := hPos 1
    change L 1 ∈ Diffeomorph.orientationPreservingSubgroup one_ne_zero
      (.mk (complexOrientationLift ℂ Sphere)) at h
    exact isQuasiconformal_of_orientationPreserving_diffeomorph (L 1)
      (Diffeomorph.mem_orientationPreservingSubgroup_iff.1 h)
  refine ⟨a, hQC, Ψ.trans Φ.symm, ?_, ?_⟩
  · intro t x hx
    rw [AmbientIsotopy.trans_apply, hLocal, hMarks t x hx, Φ.symm_apply_apply_slice]
  · intro x
    rw [AmbientIsotopy.final_trans, hEnd, hInv]
    rfl

/-- Unmarked sphere isotopy supplies quasiconformal realisation of all
finite-mark relative isotopy classes. This reduction uses only continuous
mark tracks, so the given unmarked isotopies can be purely topological. -/
theorem hasRelativeSphereQuasiconformalRealisation_of_unmarked_isotopy
    (h : ∀ α : Sphere ≃ₜ Sphere, PositiveSphereHomeomorph α →
      IsotopicToIdRel (∅ : Set Sphere) α) :
    HasRelativeSphereQuasiconformalApproximation := by
  intro A α hα
  exact exists_quasiconformal_realisation_of_sphere_isotopy_class A α (h α hα)

end Thurston
