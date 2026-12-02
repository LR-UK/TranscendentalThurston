module

public import Thurston.Teichmuller.ReplaceTopologicalMarkings
public import Thurston.Teichmuller.TopologicalToQC

@[expose] public section

/-! # Quasiconformal replacement of both markings of a meromorphic realisation -/

open Set Function Filter Topology SurfaceDynamics
open scoped Manifold ContDiff

namespace Thurston

variable {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℂ) ω S] {f : LocalMap S} {A : Set S}

/-- Replacing the target marking of a one-puncture realisation by an
isotopic quasiconformal marking gives a quasiconformal source marking.
Both markings realise the same map on the same domain. -/
theorem TopologicalHolomorphicRealisation.exists_quasiconformal_replacement_markings
    (R : TopologicalHolomorphicRealisation f A) (h : PullbackHyp A f)
    {e : S} (hsource : (f.source : Set S) = {e}ᶜ)
    (hdiscrete : ∀ x : f.source, ∀ᶠ y in 𝓝[≠] x, f.map y ≠ f.map x)
    (u₁ : S ≃ₜ R.carrier) (hU : IsQuasiconformal u₁)
    (hIso : IsotopicToIdRel A (u₁.trans R.markTarget.symm)) :
    ∃ v₁ : S ≃ₜ R.carrier, IsQuasiconformal v₁ ∧
      IsotopicToIdRel A (v₁.trans u₁.symm) ∧ v₁ e = R.markSource e ∧
      v₁ '' (f.source : Set S) = R.markSource '' (f.source : Set S) ∧
      EqOn (u₁ ∘ f.totalize ∘ v₁.symm)
        (R.markTarget ∘ f.totalize ∘ R.markSource.symm) (v₁ '' (f.source : Set S)) := by
  obtain ⟨v₁, hv, he, hV, hEq⟩ := R.exists_replacement_markings h.continuous h.singularValues
    h.finite h.forward hsource hdiscrete u₁ hIso
  have hholo : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (u₁ ∘ f.totalize ∘ v₁.symm)
      (v₁ '' (f.source : Set S)) :=
    R.holomorphic.congr_mono hEq (le_of_eq hV)
  let R' : TopologicalHolomorphicRealisation f A :=
    ⟨R.carrier, u₁, v₁, hv, hholo⟩
  have hW : ((f.source : Set S)ᶜ : Set S).Countable := by
    rw [hsource, compl_compl]
    exact countable_singleton e
  exact ⟨v₁, R'.source_quasiconformal h hW hU, hv, he, hV, hEq⟩

/-- Given the quasiconformal approximation in the required isotopy class,
the topological and quasiconformal existence statements are equivalent. -/
theorem nonempty_topologicalHolomorphicRealisation_iff_quasiconformal_of_approximation
    (h : PullbackHyp A f) {e : S} (hsource : (f.source : Set S) = {e}ᶜ)
    (hdiscrete : ∀ x : f.source, ∀ᶠ y in 𝓝[≠] x, f.map y ≠ f.map x)
    (hApprox : ∀ R : TopologicalHolomorphicRealisation f A, ∃ u : S ≃ₜ R.carrier,
      IsQuasiconformal u ∧ IsotopicToIdRel A (u.trans R.markTarget.symm)) :
    Nonempty (TopologicalHolomorphicRealisation f A) ↔ Nonempty (HolomorphicRealisation f A) := by
  refine ⟨?_, fun ⟨R⟩ => ⟨R.toTopological⟩⟩
  rintro ⟨R⟩
  obtain ⟨u, hu, hIso⟩ := hApprox R
  obtain ⟨v, hv, hiso, -, hV, hEq⟩ :=
    R.exists_quasiconformal_replacement_markings h hsource hdiscrete u hu hIso
  have hholo : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (u ∘ f.totalize ∘ v.symm)
      (v '' (f.source : Set S)) :=
    R.holomorphic.congr_mono hEq (le_of_eq hV)
  obtain ⟨K, hK⟩ := hv
  have hconf : IsConformalAEOn v (f.source : Set S)ᶜ := by
    rw [hsource, compl_compl]
    exact hK.conformalAEOn_countable (countable_singleton e)
  exact ⟨⟨R.carrier, u, v, hu, ⟨K, hK⟩, hiso, hholo, hconf⟩⟩

end Thurston
