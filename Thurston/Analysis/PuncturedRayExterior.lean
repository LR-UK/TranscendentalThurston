module

public import Thurston.Cylinder.RayArea
public import Thurston.Cylinder.MarkedGeometricLifts

@[expose] public section

/-! # Exterior conformality in the same charts as the two-time area estimate -/

open Set Filter Function Topology MeasureTheory LiZhongQC SurfaceDynamics
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

open LZBridge

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S]
  [CompactSpace S] [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  {f : LocalMap S} {A : Finset S}

/-- On the punctured source at the earlier time, the relative marking is
conformal almost everywhere off the regular covering locus. Deleted fibres
over the marks and zeros contribute only a countable exception. -/
theorem ae_dzbar_punctured_relMarking_off_regular
    (hf : Continuous f.map) (hsing : f.singularValues ⊆ (A : Set S))
    (hA : ∀ x : f.source, (x : S) ∈ (A : Set S) → f.map x ∈ (A : Set S))
    (hcount : ((f.source : Set S) ∩ f.totalize ⁻¹' (A : Set S)).Countable)
    {M N : ℕ → MarkedStructure S} {k : ℕ}
    (hcM : IsPullbackChain f M k) (hcN : IsPullbackChain f N k)
    (hR : IsQuasiconformal ((M k).marking.symm.trans (N k).marking))
    (hP : IsQuasiconformal (((M k).puncturedMarking A).symm.trans ((N k).puncturedMarking A)))
    (p₀ : puncturedOpens ((M 0).markImage A))
    {q : puncturedOpens ((M 0).markImage A) → ℂ → ℂ}
    (hq : IsHolQuadDiff q) (hqne : q ≠ 0) :
    let R := ((M k).puncturedMarking A).symm.trans ((N k).puncturedMarking A)
    let V := compDomain f (A : Set S) M k ∩
      compMapU f M k (puncturedOpens ((M 0).markImage A)) p₀ ⁻¹' {x | IsRegularPoint q x}
    ∀ x, ∀ᵐ z ∂volume, z ∈ localDomain R x →
      (((chartAt ℂ x).symm z : puncturedOpens ((M k).markImage A)) : (M k).carrier) ∉ V →
      dzbar (localExpr R x) z = 0 := by
  intro R V x
  let R' := (M k).marking.symm.trans (N k).marking
  let X := puncturedOpens ((M k).markImage A)
  let Y := puncturedOpens ((N k).markImage A)
  let j₁ : X → (M k).carrier := Subtype.val
  let j₂ : Y → (N k).carrier := Subtype.val
  let F : Set (M k).carrier := (M k).marking '' (f.iterateDomain k)ᶜ
  have hF : IsConformalAEOn R' F :=
    isConformalAEOn_relMarking_of_sing hf A.finite_toSet.isClosed hsing hcount k hcM hcN
  have hconj (u : X) (_ : u ∈ (univ : Set X)) : j₂ (R u) = R' (j₁ u) := rfl
  have hj₁ (u : X) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) j₁ u :=
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  have hj₂ (u : Y) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) j₂ u :=
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  have hw := ae_dzbar_localExpr_of_conj hP hR hF isOpen_univ hconj
    (fun u _ => hj₁ u) (fun u _ => hj₂ (R u))
    (fun _ _ => ⟨univ, univ_mem, Subtype.val_injective.injOn⟩)
    (fun _ _ => ⟨univ, univ_mem, Subtype.val_injective.injOn⟩) x
  let B := (M k).marking '' f.iterateDomain k \ V
  letI : ConnectedSpace (puncturedOpens ((M 0).markImage A)) :=
    LZBridge.connectedSpace_puncturedOpens ((M 0).markImage A)
  have hB : B.Countable := countable_sdiff_regular_ray A.finite_toSet hf hsing hA hcount
    (fun _ h => compMap_mem_markedPunctured M k h) p₀ hq hqne
  let Z := localDomain R x ∩ (j₁ ∘ (chartAt ℂ x).symm) ⁻¹' B
  have hinj : InjOn (j₁ ∘ (chartAt ℂ x).symm) Z :=
    Subtype.val_injective.comp_injOn ((chartAt ℂ x).symm.injOn.mono fun _ hz => hz.1.1)
  have hZ : Z.Countable :=
    MapsTo.countable_of_injOn (f := j₁ ∘ (chartAt ℂ x).symm) (fun _ hz => hz.2) hinj hB
  have hz₀ : ∀ᵐ z ∂volume, z ∉ Z := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using hZ.measure_zero (volume : Measure ℂ)
  filter_upwards [hw, hz₀] with z hz hz'
  intro hzD hzV
  apply hz hzD
  refine ⟨mem_univ _, ?_⟩
  change j₁ ((chartAt ℂ x).symm z) ∈ F
  let u := j₁ ((chartAt ℂ x).symm z)
  have hu : u ∉ (M k).marking '' f.iterateDomain k := fun hu => hz' ⟨hzD, hu, hzV⟩
  refine ⟨(M k).marking.symm u, ?_, (M k).marking.apply_symm_apply u⟩
  intro h
  exact hu ⟨(M k).marking.symm u, h, (M k).marking.apply_symm_apply u⟩

end Thurston
