module

public import Thurston.Analysis.ActualAngularMass

@[expose] public section

/-! # Actual covering maps on the punctured pullback ray -/

open Set Topology LiZhongQC SurfaceDynamics
open scoped Manifold ContDiff
noncomputable section

namespace Thurston

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S]
  [CompactSpace S] [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  {f : LocalMap S} {A : Finset S}

/-- The regular composite covering, already constructed in the ambient
surface, has its whole source inside the punctured source. -/
theorem isCoveringMap_puncturedCompMap
    (hf : Continuous f.map) (hsing : f.singularValues ⊆ (A : Set S))
    (hA : ∀ x : f.source, (x : S) ∈ (A : Set S) → f.map x ∈ A)
    (M : ℕ → MarkedStructure S) (k : ℕ)
    (p : puncturedOpens ((M 0).markImage A)) :
    IsCoveringMap (fun v : {v : puncturedOpens ((M k).markImage A) |
      (v : (M k).carrier) ∈ compDomain f (A : Set S) M k} => puncturedCompMap f M A k p v) := by
  classical
  let U := puncturedOpens ((M 0).markImage A)
  let Y := puncturedOpens ((M k).markImage A)
  let D := compDomain f (A : Set S) M k
  let V := {y : Y | (y : (M k).carrier) ∈ D}
  have hUnmarked : (U : Set (M 0).carrier) ⊆ ((M 0).marking '' (A : Set S))ᶜ := by
    rw [← Finset.coe_image]
    exact fun _ h => h
  have hU y (hy : y ∈ D) := compMap_mem_markedPunctured M k hy
  obtain ⟨P, hP, hp⟩ := exists_isCoveringMap_compMapU A.finite_toSet hf hsing hA M k hUnmarked hU p
  have hy (y : D) : (y : (M k).carrier) ∈ (Y : Set (M k).carrier) := by
    have hD : (M k).marking.symm (y : (M k).carrier) ∈ f.regularIterateDomain (A : Set S) k :=
      y.2
    have hnot := f.regularIterateDomain_subset_compl hA k hD
    change (y : (M k).carrier) ∉ ((M k).markImage A : Set (M k).carrier)
    rw [MarkedStructure.markImage, Finset.coe_image]
    rintro ⟨x, hx, hxy⟩
    exact hnot ((show x = (M k).marking.symm y from ((M k).marking.eq_symm_apply).2 hxy) ▸ hx)
  let e : V ≃ₜ D :=
    {
    toFun v := ⟨v.1, v.2⟩
    invFun y := ⟨⟨y, hy y⟩, y.2⟩
    left_inv _ := rfl
    right_inv _ := rfl
    continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  have he : (fun v : V => puncturedCompMap f M A k p v) = P ∘ e := by
    funext v
    exact (hp v.1 v.2).symm
  change IsCoveringMap (fun v : V => puncturedCompMap f M A k p v)
  rw [he]
  exact hP.comp_homeomorph e

/-- Restricting the actual composite to the regular points of a
holomorphic quadratic differential gives the covering used for the
positive-mass sheet selection. -/
theorem isCoveringMap_puncturedRegularRayDomain
    (hf : Continuous f.map) (hsing : f.singularValues ⊆ (A : Set S))
    (hA : ∀ x : f.source, (x : S) ∈ (A : Set S) → f.map x ∈ A)
    (M : ℕ → MarkedStructure S) (k : ℕ)
    (p : puncturedOpens ((M 0).markImage A))
    (q : puncturedOpens ((M 0).markImage A) → ℂ → ℂ) :
    IsCoveringMap (fun v : puncturedRegularRayDomain f A M k p q =>
      (⟨puncturedCompMap f M A k p v, v.2.2⟩ : {x | IsRegularPoint q x})) :=
  isCoveringMap_inter_preimage (isCoveringMap_puncturedCompMap hf hsing hA M k p)
    (fun _ _ => rfl) {x | IsRegularPoint q x}

end Thurston
