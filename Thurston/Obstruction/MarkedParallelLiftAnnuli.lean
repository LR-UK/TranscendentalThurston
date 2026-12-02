module

public import Thurston.Obstruction.ParallelLiftAnnuli
public import Thurston.Cylinder.OriginalCylinderFamily

@[expose] public section

/-! # The serial lower bound on the actual marked pullback surface -/

open Set Function SurfaceDynamics LiZhongQC
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

open LZBridge

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  {f : LocalMap S} {A : Finset S}

/-- The serial inequality on the actual marked pullback bounds the sum of all
degree-weighted target annuli with lift class `α` by the modulus of `α`. -/
theorem tsum_geometric_mod_div_degree_le_markedMod
    (hf : Continuous f.map) (hsing : f.singularValues ⊆ (A : Set S))
    (hA : ∀ x : f.source, (x : S) ∈ (A : Set S) → f.map x ∈ (A : Set S))
    {M : ℕ → MarkedStructure S} {k : ℕ} (hc : IsPullbackChain f M k)
    (p₀ : puncturedOpens ((M 0).markImage A))
    {π : ℂ → (M k).carrier} (hπ : MS.IsHoloDiscCover ((M k).markImage A : Set _) π)
    (α : CurveRep A) {ι : Type*} (β : ι → CurveRep A)
    (D : ι → ConfAnnulus (puncturedOpens ((M 0).markImage A)))
    (hD : ∀ j, (D j).HasCore (((M 0).puncturedMarking A : C(_, _)).comp (β j).loop))
    (hdisj : Pairwise fun i j => Disjoint (D i).image (D j).image) :
    (∑' L : Σ j, GeometricLiftsInClass hA k α (β j),
      (D L.1).mod * ((L.2.1.choose.degree : ℕ) : ℝ≥0∞)⁻¹) ≤
      SimpleClass.mod (M k) (Quotient.mk _ α) := by
  classical
  let U := puncturedOpens ((M 0).markImage A)
  let V : TopologicalSpace.Opens (M k).carrier :=
    ⟨compDomain f (A : Set S) M k, isOpen_compDomain hf A.finite_toSet.isClosed M k⟩
  let hV := compDomain_subset_markedPunctured hA M k
  let G := compMapU f M k U p₀
  let p : V → U := fun z => G z
  let J : C(V, puncturedOpens ((M k).markImage A)) := ⟨inclusion hV, continuous_inclusion hV⟩
  let α' : C(Circle, puncturedOpens ((M k).markImage A)) :=
    (((M k).puncturedMarking A) : C(puncturedOpens A, puncturedOpens ((M k).markImage A))).comp α.loop
  let β' (j : ι) : C(Circle, U) :=
    ((M 0).puncturedMarking A : C(puncturedOpens A, U)).comp (β j).loop
  let C : CurveRep ((M k).markImage A) :=
    ⟨α', ((M k).puncturedMarking A).injective.comp α.simple,
      isEssentialLoop_comp_homeomorph ((M k).puncturedMarking A) α.essential,
      not_isPeripheralLoop_puncturedMarking (M k) α.nonperipheral⟩
  have hUc : (U : Set (M 0).carrier) ⊆ ((M 0).marking '' (A : Set S))ᶜ := by
    rw [← Finset.coe_image]
    exact fun _ h => h
  have hU y (hy : y ∈ compDomain f (A : Set S) M k) := compMap_mem_markedPunctured M k hy
  obtain ⟨pr, hpr, heq⟩ :=
    exists_isCoveringMap_compMapU A.finite_toSet hf hsing hA M k hUc hU p₀
  have hcov : IsCoveringMap p := by
    convert hpr using 1
    funext y
    exact (heq y y.2).symm
  have hval (z : V) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun y : V => (y : (M k).carrier)) z :=
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  have hp (z : V) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) p z :=
    (mdifferentiableAt_compMapU hc p₀ z.2.1 (hU z z.2)).comp z (hval z)
  have hJ (z : V) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) J z := mdifferentiableAt_of_val' (hval z)
  have hβ (j : ι) : Injective (β' j) :=
    ((M 0).puncturedMarking A).injective.comp (β j).simple
  have h := tsum_mod_div_degree_le_curveMod hcov hp hπ J (inclusion_injective hV) hJ C β' hβ D hD hdisj
  choose e he using fun j => exists_equiv_geometricLiftsInClass_marked hf hsing hA M k p₀ α (β j)
  let E := Equiv.sigmaCongrRight e
  have hsum := E.tsum_eq (fun L => (D L.1).mod * ((L.2.1.choose.degree : ℕ) : ℝ≥0∞)⁻¹)
  change (∑' L : Σ j, GeometricLiftsInClass hA k α (β j),
    (D L.1).mod * (((e L.1 L.2).1.choose.degree : ℕ) : ℝ≥0∞)⁻¹) = _ at hsum
  simp_rw [he] at hsum
  rw [hsum]
  exact h

end Thurston
