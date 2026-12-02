module

public import Thurston.Proof.ChallengeOrbitAndLiftBridge
public import Thurston.Teichmuller.FiniteTypeFactorisation
public import Thurston.Teichmuller.FiniteTypeIslands

@[expose] public section

open Set Function Filter Topology TopologicalSpace SurfaceDynamics
open scoped Manifold ContDiff

namespace TranscendentalThurston

universe u

variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]

/-- At an isolated boundary point the totalized map and the ambient
function have the same limit behaviour. -/
theorem noIsolatedRemovableSingularities_of_finiteType
    {Ω : Opens S} {f : S → S} (hf : FiniteType Ω f) :
    Thurston.HasNoIsolatedRemovableSingularities (Ω : Set S) (asLocalMap Ω f).totalize := by
  intro x hx hNear y hLimit
  have hxΩ : x ∉ (Ω : Set S) := by
    rw [frontier, Ω.isOpen.interior_eq] at hx
    exact hx.2
  have hEqual : (asLocalMap Ω f).totalize =ᶠ[𝓝[≠] x] f :=
    (show ∀ᶠ z in 𝓝[≠] x, z ∈ (Ω : Set S) from hNear).mono
      (fun z hz => (asLocalMap Ω f).totalize_eq hz)
  have hSub : (Ω : Set S) ⊆ ({x} : Set S)ᶜ := by
    intro z hz hz'
    exact hxΩ (mem_singleton_iff.1 hz' ▸ hz)
  exact hf.2.2.2 x hxΩ hNear ⟨y, (hLimit.congr' hEqual).mono_left (nhdsWithin_mono _ hSub)⟩

/-- The local factorisation specified in the public definition gives
the marked structure needed by the ambient Beltrami solution. -/
theorem isLocallyFactorisedQuasiregular_of_quasiregularOn
    {Ω : Opens S} {f : S → S}
    (hQC : ∀ {W : Type u} [TopologicalSpace W] [ChartedSpace ℂ W] (ψ : Ω ≃ₜ W),
      AnalyticallyQuasiregularOn univ ψ → Thurston.IsQuasiconformal ψ)
    (hf : QuasiregularOn Ω f) :
    Thurston.LocalMap.IsLocallyFactorisedQuasiregular (asLocalMap Ω f) := by
  obtain ⟨W, t, c, m, ψ, h, hψ, hH, hEq⟩ := hf
  let _ : TopologicalSpace W := t
  let _ : ChartedSpace ℂ W := c
  let _ : IsManifold 𝓘(ℂ) ω W := m
  let M : Thurston.MarkedStructure (asLocalMap Ω f).source := ⟨W, ψ, hQC ψ hψ⟩
  refine ⟨M, ?_⟩
  have hRead : (asLocalMap Ω f).map ∘ M.marking.symm = h := by
    funext z
    change f (ψ.symm z) = h z
    rw [← hEq (ψ.symm z), ψ.apply_symm_apply]
  rwa [hRead]

/-- The local quasiregular factorisation supplies continuity of the
original partial map. -/
theorem continuous_asLocalMap_of_quasiregularOn {Ω : Opens S} {f : S → S}
    (hf : QuasiregularOn Ω f) : Continuous (asLocalMap Ω f).map := by
  obtain ⟨W, t, c, m, ψ, h, _, hH, hEq⟩ := hf
  let _ : TopologicalSpace W := t
  let _ : ChartedSpace ℂ W := c
  let _ : IsManifold 𝓘(ℂ) ω W := m
  have hRead : (asLocalMap Ω f).map = h ∘ ψ := funext (fun z => (hEq z).symm)
  rw [hRead]
  exact hH.continuous.comp ψ.continuous

end TranscendentalThurston

