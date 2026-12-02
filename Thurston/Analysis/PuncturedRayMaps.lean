module

public import Thurston.Cylinder.MarkedGeometricLifts

@[expose] public section

/-! # The actual marked composites on the punctured surfaces commute with the ray markings -/

open Set Filter Function Topology LiZhongQC SurfaceDynamics
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

open LZBridge

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S]
  [CompactSpace S] [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  {f : LocalMap S} {A : Finset S}

/-- The actual marked composite written on the punctured source and target. -/
def puncturedCompMap (f : LocalMap S) (M : ℕ → MarkedStructure S) (A : Finset S) (k : ℕ)
    (p₀ : puncturedOpens ((M 0).markImage A)) (z : puncturedOpens ((M k).markImage A)) :
    puncturedOpens ((M 0).markImage A) :=
  compMapU f M k (puncturedOpens ((M 0).markImage A)) p₀ z

/-- The labelled marking change carries the regular composite domain at one
time to the corresponding domain at the other time. -/
theorem punctured_compDomain_mem_iff (M N : ℕ → MarkedStructure S) (k : ℕ)
    (z : puncturedOpens ((M k).markImage A)) :
    ↑((((M k).puncturedMarking A).symm.trans ((N k).puncturedMarking A)) z) ∈
      compDomain f (A : Set S) N k ↔ (z : (M k).carrier) ∈ compDomain f (A : Set S) M k := by
  change (N k).marking.symm ((N k).marking ((M k).marking.symm (z : (M k).carrier))) ∈
    {u | u ∈ f.iterateDomain k ∧ f.totalize^[k] u ∉ (A : Set S)} ↔ _
  rw [(N k).marking.symm_apply_apply]
  rfl

/-- The actual composite commutes with both labelled punctured marking
changes on the regular composite domain. -/
theorem puncturedCompMap_comp_markings (M N : ℕ → MarkedStructure S) (k : ℕ)
    (p₀ : puncturedOpens ((M 0).markImage A)) (p₁ : puncturedOpens ((N 0).markImage A))
    (z : puncturedOpens ((M k).markImage A)) (hz : (z : (M k).carrier) ∈ compDomain f (A : Set S) M k) :
    puncturedCompMap f N A k p₁ ((((M k).puncturedMarking A).symm.trans ((N k).puncturedMarking A)) z) =
      (((M 0).puncturedMarking A).symm.trans ((N 0).puncturedMarking A)) (puncturedCompMap f M A k p₀ z) := by
  let R := ((M k).puncturedMarking A).symm.trans ((N k).puncturedMarking A)
  let P := ((M 0).puncturedMarking A).symm.trans ((N 0).puncturedMarking A)
  have hRz : ((R z) : (N k).carrier) ∈ compDomain f (A : Set S) N k :=
    (punctured_compDomain_mem_iff (f := f) M N k z).2 hz
  apply Subtype.ext
  change (compMapU f N k _ p₁ (R z) : (N 0).carrier) =
    (N 0).marking ((M 0).marking.symm (compMapU f M k _ p₀ z : (M 0).carrier))
  rw [compMapU_val (compMap_mem_markedPunctured N k hRz), compMapU_val (compMap_mem_markedPunctured M k hz)]
  change (N 0).marking (f.totalize^[k] ((N k).marking.symm ((N k).marking ((M k).marking.symm (z : (M k).carrier))))) =
    (N 0).marking ((M 0).marking.symm ((M 0).marking (f.totalize^[k] ((M k).marking.symm (z : (M k).carrier)))))
  rw [(N k).marking.symm_apply_apply, (M 0).marking.symm_apply_apply]

/-- The punctured composite is holomorphic and locally injective near every
point of its regular domain. -/
theorem puncturedCompMap_holomorphic_locallyInjective
    (hf : Continuous f.map) (hsing : f.singularValues ⊆ (A : Set S))
    (hA : ∀ x : f.source, (x : S) ∈ (A : Set S) → f.map x ∈ (A : Set S))
    {M : ℕ → MarkedStructure S} {k : ℕ} (hc : IsPullbackChain f M k)
    (p₀ : puncturedOpens ((M 0).markImage A)) {z : puncturedOpens ((M k).markImage A)}
    (hz : (z : (M k).carrier) ∈ compDomain f (A : Set S) M k) :
    (∀ᶠ y in 𝓝 z, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (puncturedCompMap f M A k p₀) y) ∧
      ∃ D ∈ 𝓝 z, InjOn (puncturedCompMap f M A k p₀) D := by
  classical
  let U := puncturedOpens ((M 0).markImage A)
  let V := compDomain f (A : Set S) M k
  let G := compMapU f M k U p₀
  have hV : IsOpen V := isOpen_compDomain hf A.finite_toSet.isClosed M k
  have hUc : (U : Set (M 0).carrier) ⊆ ((M 0).marking '' (A : Set S))ᶜ := by
    rw [← Finset.coe_image]
    exact fun _ h => h
  have hU y (hy : y ∈ V) := compMap_mem_markedPunctured M k hy
  obtain ⟨p, hp, he⟩ :=
    exists_isCoveringMap_compMapU A.finite_toSet hf hsing hA M k hUc hU p₀
  have hloc := injOn_nhds_of_isCoveringMap' hV hp he (z : (M k).carrier) hz
  refine ⟨?_, ?_⟩
  · filter_upwards [(continuous_subtype_val.continuousAt (x := z)).eventually (hV.mem_nhds hz)] with y hy
    exact (mdifferentiableAt_compMapU hc p₀ hy.1 (hU y hy)).comp y
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
  · obtain ⟨D, hD, hDi⟩ := hloc
    exact ⟨Subtype.val ⁻¹' D, (continuous_subtype_val.continuousAt (x := z)).eventually hD,
      hDi.comp Subtype.val_injective.injOn (fun _ h => h)⟩

end Thurston
