module

public import Thurston.Cylinder.MarkedGeometricLifts

@[expose] public section

/-! # Rewriting the ray's geometric cylinder sum in the original marking -/

open Set Function SurfaceDynamics LiZhongQC
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S]
  [CompactSpace S] [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  {f : LocalMap S}

/-- One horizontal-core parametrisation for each distinct maximal vertical cylinder. -/
structure OriginalCylinderFamily (m : MarkedStructure S) (A : Finset S)
    (q : puncturedOpens (m.markImage A) → ℂ → ℂ) (τ : Type*) where
  chart : τ → FlatCylChart q
  core : τ → CurveRep A
  height : τ → ℝ
  height_mem : ∀ j, height j ∈ Ioo 0 (chart j).w
  core_param : ∀ j (t : ℝ),
    m.puncturedMarking A ((core j).loop (Circle.exp (2 * Real.pi * t))) =
      (chart j).F (((chart j).ℓ : ℂ) * (t : ℂ) + (height j : ℂ) * Complex.I)
  maximal : ∀ j, ∀ E : FlatCylChart q,
    (chart j).F '' flatStrip (chart j).w ⊆ E.F '' flatStrip E.w →
    E.F '' flatStrip E.w ⊆ (chart j).F '' flatStrip (chart j).w
  image_inj : Injective fun j => (chart j).F '' flatStrip (chart j).w
  covers_images : ∀ E : FlatCylChart q,
    (∀ E' : FlatCylChart q, E.F '' flatStrip E.w ⊆ E'.F '' flatStrip E'.w →
      E'.F '' flatStrip E'.w ⊆ E.F '' flatStrip E.w) →
    ∃ j, (chart j).F '' flatStrip (chart j).w = E.F '' flatStrip E.w

/-- The exact limit sum of cylinder moduli on the reference surface is the
geometric degree-weighted sum in the original punctured marking. -/
theorem tsum_countedCylinder_mod_eq_geometric_sum
    {A : Finset S} (hf : Continuous f.map) (hsing : f.singularValues ⊆ (A : Set S))
    (hA : ∀ x : f.source, (x : S) ∈ (A : Set S) → f.map x ∈ (A : Set S))
    {M : ℕ → MarkedStructure S} {k : ℕ} (hc : IsPullbackChain f M k)
    (p₀ : puncturedOpens ((M 0).markImage A))
    {q : puncturedOpens ((M 0).markImage A) → ℂ → ℂ} (hq : IsHolQuadDiff q)
    {τ : Type*} (D : OriginalCylinderFamily (M 0) A q τ)
    {π : ℂ → (M k).carrier} (hπ : MS.IsHoloDiscCover ((M k).markImage A : Set _) π)
    (α : CurveRep A) :
    let V : TopologicalSpace.Opens (M k).carrier :=
      ⟨compDomain f (A : Set S) M k, isOpen_compDomain hf A.finite_toSet.isClosed M k⟩
    let hV := compDomain_subset_markedPunctured hA M k
    let G := compMapU f M k (puncturedOpens ((M 0).markImage A)) p₀
    let α' := ((M k).puncturedMarking A : C(puncturedOpens A, puncturedOpens ((M k).markImage A))).comp α.loop
    (∑' i : countedCylinderImages q G V hV α',
      ENNReal.ofReal ((countedCylinder i).lift.w / (countedCylinder i).lift.ℓ)) =
      ∑' L : Σ j : τ, GeometricLiftsInClass hA k α (D.core j),
        ENNReal.ofReal (((D.chart L.1).w / (D.chart L.1).ℓ) / L.2.1.choose.degree) := by
  classical
  intro V hV G α'
  let X := puncturedOpens ((M 0).markImage A)
  let U := (M 0).puncturedMarking A
  let β' (j : τ) := (U : C(puncturedOpens A, X)).comp (D.core j).loop
  have hβi j : Injective (β' j) := U.injective.comp (D.core j).simple
  have hβe j : IsEssentialLoop (β' j) := isEssentialLoop_comp_homeomorph U (D.core j).essential
  have hUc : (puncturedOpens ((M 0).markImage A) : Set (M 0).carrier) ⊆
      ((M 0).marking '' (A : Set S))ᶜ := by
    rw [← Finset.coe_image]
    exact fun _ h => h
  have hU y (hy : y ∈ compDomain f (A : Set S) M k) :=
    compMap_mem_markedPunctured M k hy
  obtain ⟨pr, hpr, hprG⟩ :=
    exists_isCoveringMap_compMapU A.finite_toSet hf hsing hA M k hUc hU p₀
  have hcov : IsCoveringMap (fun y : V => G y) := by
    convert hpr using 1
    funext y
    exact (hprG y y.2).symm
  have hG (y : (M k).carrier) (hy : y ∈ V) :
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G y := mdifferentiableAt_compMapU hc p₀ hy.1 (hU y hy)
  let C : CurveRep ((M k).markImage A) :=
    ⟨α', ((M k).puncturedMarking A).injective.comp α.simple,
      isEssentialLoop_comp_homeomorph ((M k).puncturedMarking A) α.essential,
      not_isPeripheralLoop_puncturedMarking (M k) α.nonperipheral⟩
  obtain ⟨P, hP⟩ := exists_equiv_countedCylinderImages_closedCores hq hcov hG hV hπ C
    D.chart D.maximal D.image_inj D.covers_images D.height D.height_mem β' hβi hβe D.core_param
  choose e he using fun j => exists_equiv_geometricLiftsInClass_marked hf hsing hA M k p₀ α (D.core j)
  let E := (Equiv.sigmaCongrRight e).trans P
  have hEq (L : Σ j : τ, GeometricLiftsInClass hA k α (D.core j)) :
      ENNReal.ofReal ((countedCylinder (E L)).lift.w / (countedCylinder (E L)).lift.ℓ) =
        ENNReal.ofReal (((D.chart L.1).w / (D.chart L.1).ℓ) / L.2.1.choose.degree) := by
    rw [← (countedCylinder (E L)).annulus_mod hV]
    have h := hP ((Equiv.sigmaCongrRight e) L)
    change ((countedCylinder (E L)).annulus hV).mod =
      ENNReal.ofReal (((D.chart L.1).w / (D.chart L.1).ℓ) / (e L.1 L.2).1.choose.degree) at h
    exact h.trans (congrArg (fun d : ℕ => ENNReal.ofReal (((D.chart L.1).w / (D.chart L.1).ℓ) / d))
      (he L.1 L.2))
  have hsum := E.tsum_eq (fun i => ENNReal.ofReal
    ((countedCylinder i).lift.w / (countedCylinder i).lift.ℓ))
  rw [← hsum]
  exact tsum_congr hEq

end Thurston
