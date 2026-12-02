module

public import Thurston.Teichmuller.TopologicalRealisation
public import Thurston.Teichmuller.LiftAcrossPunctures

@[expose] public section

/-! # Changing the marking of a one-puncture topological realisation -/

open Set Function Filter Topology TauCeti unitInterval SurfaceDynamics
open scoped Manifold

noncomputable section

namespace Thurston

/-- An isotopic replacement of the target marking lifts to a replacement
of the source marking. The new source marking agrees at the omitted point,
and the realised holomorphic function stays the same on its whole domain. -/
theorem TopologicalHolomorphicRealisation.exists_replacement_markings
    {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
    {f : LocalMap S} {A : Set S} (R : TopologicalHolomorphicRealisation f A)
    (hf : Continuous f.map) (hsing : f.singularValues ⊆ A) (hA : A.Finite)
    (hforward : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    {e : S} (hsource : (f.source : Set S) = {e}ᶜ)
    (hdiscrete : ∀ x : f.source, ∀ᶠ y in 𝓝[≠] x, f.map y ≠ f.map x)
    (u₁ : S ≃ₜ R.carrier) (hIso : IsotopicToIdRel A (u₁.trans R.markTarget.symm)) :
    ∃ v₁ : S ≃ₜ R.carrier,
      IsotopicToIdRel A (v₁.trans u₁.symm) ∧ v₁ e = R.markSource e ∧
      v₁ '' (f.source : Set S) = R.markSource '' (f.source : Set S) ∧
      EqOn (u₁ ∘ f.totalize ∘ v₁.symm)
        (R.markTarget ∘ f.totalize ∘ R.markSource.symm) (v₁ '' (f.source : Set S)) := by
  have hIso₀ := hIso
  obtain ⟨Φ, hΦA, hΦ⟩ := hIso₀
  obtain ⟨Ψ, hΨe, hΨfix, hΨ⟩ :=
    exists_lifted_isotopy_off_one_point hf hsing hA hsource hdiscrete Φ hΦA
  let J := Ψ.finalHomeomorph
  let v₁ := J.trans R.markSource
  have hJe : J e = e := by
    simpa only [J, AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply] using hΨe 1
  have hJ : IsotopicToIdRel A J := by
    refine ⟨Ψ, fun t x hx => ?_, fun x => (Ψ.finalHomeomorph_apply x).symm⟩
    by_cases hx' : x ∈ f.source
    · exact hΨfix t ⟨x, hx'⟩ (hforward ⟨x, hx'⟩ hx)
    · have he : x = e := by
        change x ∉ (f.source : Set S) at hx'
        simpa [hsource] using hx'
      exact he ▸ hΨe t
  have hv : IsotopicToIdRel A (v₁.trans u₁.symm) := by
    apply ((hJ.trans R.isotopic).trans hIso.symm).congr
    intro x
    change u₁.symm (R.markTarget (R.markTarget.symm (R.markSource (J x)))) =
      u₁.symm (R.markSource (J x))
    rw [R.markTarget.apply_symm_apply]
  have hdom (x : S) : J x ∈ (f.source : Set S) ↔ x ∈ (f.source : Set S) := by
    rw [hsource]
    change J x ≠ e ↔ x ≠ e
    exact not_congr ⟨fun h => J.injective (h.trans hJe.symm), fun h => h ▸ hJe⟩
  have hU : v₁ '' (f.source : Set S) = R.markSource '' (f.source : Set S) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨J x, (hdom x).2 hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      have h : J (J.symm x) ∈ (f.source : Set S) := by
        rwa [J.apply_symm_apply]
      exact ⟨J.symm x, (hdom (J.symm x)).1 h, congrArg R.markSource (J.apply_symm_apply x)⟩
  refine ⟨v₁, hv, congrArg R.markSource hJe, hU, ?_⟩
  rintro y ⟨x, hx, rfl⟩
  obtain ⟨z, hz, hfz⟩ := hΨ 1 ⟨x, hx⟩
  have hzx : (z : S) = J x := by
    simpa only [J, AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply] using hz
  change u₁ (f.totalize (v₁.symm (v₁ x))) =
    R.markTarget (f.totalize (R.markSource.symm (R.markSource (J x))))
  rw [v₁.symm_apply_apply, R.markSource.symm_apply_apply, ← hzx, f.totalize_eq hx, f.totalize_eq z.2,
    hfz, ← Φ.final_apply, hΦ]
  exact (R.markTarget.apply_symm_apply (u₁ (f.map ⟨x, hx⟩))).symm

end Thurston
