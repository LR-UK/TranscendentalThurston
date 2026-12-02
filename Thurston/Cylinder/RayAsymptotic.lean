module

public import Thurston.Cylinder.CountedCylinderRay
public import Thurston.Cylinder.RayLengthClause

@[expose] public section

/-! # Modulus asymptotics on the actual marked pullback ray -/

open Set Filter Topology LiZhongQC
open scoped Manifold ContDiff ENNReal unitInterval

noncomputable section

namespace Thurston

variable {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  {f : SurfaceDynamics.LocalMap S}

/-- The composite domain is contained in the punctured depth-`k` surface. -/
theorem compDomain_subset_markedPunctured {A : Finset S}
    (hA : ∀ x : f.source, (x : S) ∈ (A : Set S) → f.map x ∈ (A : Set S))
    (M : ℕ → MarkedStructure S) (k : ℕ) :
    compDomain f (A : Set S) M k ⊆ puncturedOpens ((M k).markImage A) := by
  change compDomain f (A : Set S) M k ⊆ ((M k).markImage A : Set (M k).carrier)ᶜ
  simpa only [MarkedStructure.markImage, Finset.coe_image] using compDomain_subset_punctured hA M k

set_option maxHeartbeats 3000000 in
/-- The normalised modulus of a simple essential nonperipheral class converges to the
sum of the moduli of the finite-degree lifts of maximal vertical cylinders in that class.
The finite flat area and the null critical set are the analytic properties of the
admissible differential on the base. -/
theorem tendsto_cylinder_asymptotic_ray {A : Finset S} (hf : Continuous f.map)
    (hsing : f.singularValues ⊆ (A : Set S))
    (hA : ∀ x : f.source, (x : S) ∈ (A : Set S) → f.map x ∈ (A : Set S))
    (hcount : ((f.source : Set S) ∩ f.totalize ⁻¹' (A : Set S)).Countable)
    {M₀ : ℕ → MarkedStructure S} (M : ℝ → ℕ → MarkedStructure S) {k : ℕ}
    (hc₀ : IsPullbackChain f M₀ k) (hc : ∀ t ≥ 0, IsPullbackChain f (M t) k)
    {U₀ : TopologicalSpace.Opens (M₀ 0).carrier} [ConnectedSpace U₀]
    (hU₀C : (U₀ : Set (M₀ 0).carrier) ⊆ ((M₀ 0).marking '' (A : Set S))ᶜ)
    (hU₀ : ∀ y ∈ compDomain f (A : Set S) M₀ k, compMap f M₀ k y ∈ U₀)
    (p₀ : U₀) {q : U₀ → ℂ → ℂ} (hq : IsHolQuadDiff q) (hqne : q ≠ 0)
    (hfin : quadDiffNorm q ≠ ⊤) (hnull : IsAreaNull (s26v_E (-q)))
    (hray : ∀ t ≥ 0, ∃ (U : TopologicalSpace.Opens (M t 0).carrier) (TU : U₀ ≃ₜ U)
      (q' : U → ℂ → ℂ) (kk : ℝ),
      (∀ x : U₀, ((TU x : U) : (M t 0).carrier) =
        ((M₀ 0).marking.symm.trans (M t 0).marking) x) ∧
      IsTeichmullerMap TU q q' kk ∧ (1 + kk) / (1 - kk) = Real.exp (2 * t))
    {πbase : ℂ → (M₀ 0).carrier} (hπbase : MS.IsHoloDiscCover ((M₀ 0).marking '' (A : Set S)) πbase)
    {π₀ : ℂ → (M₀ k).carrier} (hπ₀ : MS.IsHoloDiscCover ((M₀ k).markImage A : Set _) π₀)
    (hπ : ∀ t ≥ 0, ∃ π : ℂ → (M t k).carrier, MS.IsHoloDiscCover ((M t k).markImage A : Set _) π)
    [MeasurableSpace (M₀ k).carrier] [BorelSpace (M₀ k).carrier]
    {x : ℕ → (M₀ k).carrier} {P : ℕ → Set (M₀ k).carrier} (hP : IsChartPartition _ x P)
    {x₀ : ℕ → U₀} {P₀ : ℕ → Set U₀} (hP₀ : IsChartPartition U₀ x₀ P₀)
    {ψ : PartitionOfUnity (M₀ k).carrier (M₀ k).carrier}
    (hψ : ψ.IsSubordinate fun i => (chartAt ℂ i).source)
    (β : C(Circle, puncturedOpens A)) (hβs : Function.Injective β)
    (hβe : IsEssentialLoop β) (hβp : ¬ IsPeripheralLoop A β) :
    let G := compMapU f M₀ k U₀ p₀
    let D₀ : TopologicalSpace.Opens (M₀ k).carrier :=
      ⟨compDomain f (A : Set S) M₀ k, isOpen_compDomain hf A.finite_toSet.isClosed M₀ k⟩
    let hD₀ := compDomain_subset_markedPunctured hA M₀ k
    let α := ((M₀ k).puncturedMarking A : C(puncturedOpens A, puncturedOpens ((M₀ k).markImage A))).comp β
    let ι := countedCylinderImages q G D₀ hD₀ α
    Tendsto (fun t => ENNReal.ofReal (Real.exp (-(2 * t))) * markedMod A (M t k) β) atTop
      (𝓝 (∑' i : ι, ENNReal.ofReal ((countedCylinder i).lift.w / (countedCylinder i).lift.ℓ))) := by
  classical
  intro G D₀ hD₀ α ι
  letI : SecondCountableTopology (M₀ k).carrier := ChartedSpace.secondCountable_of_sigmaCompact ℂ _
  let V := (D₀ : Set (M₀ k).carrier) ∩ G ⁻¹' {y | IsRegularPoint q y}
  let D : ι → LiftedMaximalCylinder q G D₀ := countedCylinder
  have hno := no_entire_natural_of_disc_cover hπbase hU₀C (q := -q)
  obtain ⟨pr, hpr, hprG⟩ :=
    exists_isCoveringMap_compMapU A.finite_toSet hf hsing hA M₀ k hU₀C hU₀ p₀
  have hcov : IsCoveringMap (fun y : D₀ => G y) := by
    convert hpr using 1
    funext y
    exact (hprG y y.2).symm
  haveI : Countable ι :=
    countedCylinderImages_countable (hV := hD₀) (α := α) hq hno hcov
  have hαs : Function.Injective α := ((M₀ k).puncturedMarking A).injective.comp hβs
  have hαe : IsEssentialLoop α := isEssentialLoop_comp_homeomorph ((M₀ k).puncturedMarking A) hβe
  have hαp : ¬ IsPeripheralLoop ((M₀ k).markImage A) α := not_isPeripheralLoop_puncturedMarking (M₀ k) hβp
  let B : ℝ≥0∞ := ∑' i : ι, ENNReal.ofReal ((D i).lift.w / (D i).lift.ℓ)
  have hB : B ≠ ⊤ := ne_of_lt <|
    (tsum_countedCylinder_mod_le (hV := hD₀) hq hno hcov hπ₀ hαe hαp).trans_lt
      (curveMod_lt_top_puncturedOpens hπ₀ α hαe hαp)
  have hb : ENNReal.ofReal B.toReal = B := ENNReal.ofReal_toReal hB
  have hG (y : (M₀ k).carrier) (hy : y ∈ D₀) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G y :=
    mdifferentiableAt_compMapU hc₀ p₀ hy.1 (hU₀ y hy)
  have hdens : CylinderDensityHyp (fun t => M t k) β B.toReal := by
    refine cylinderDensityHyp_of_ray hf hsing hA hcount M hc₀ hc hU₀C hU₀ p₀ hq hqne hray hP hψ
      β hβe hβp hnull (fun i => (D i).lift) ENNReal.toReal_nonneg (by rw [hb])
      (fun i => (D i).in_locus) ?_
    intro γ hγ hclass hleaf hcγ
    obtain ⟨c, hc, hc₀⟩ := hcγ
    obtain ⟨E, d, Et, hEtA, hEmax, hd, hw, hℓ, hproj, hEtV, hcore, hγEt⟩ :=
      exists_maximal_cylinder_lift_of_marked_leaf hq hD₀ hcov hG hπ₀ α hαs hαe hαp
        γ (fun t => (hγ t).1) hclass hleaf hc hc₀ hP₀ hfin
    let L : LiftedMaximalCylinder q G D₀ :=
      ⟨E, Et, hEmax, d, hd, hw, hℓ, hproj, hEtV⟩
    let i : ι := ⟨L.image, ⟨L, rfl, hcore⟩⟩
    refine ⟨i, fun t => ?_⟩
    change (γ.1 t : (M₀ k).carrier) ∈ (D i).image
    rw [countedCylinder_image]
    exact hγEt t
  have hlow : ∀ᶠ t : ℝ in atTop, ENNReal.ofReal B.toReal ≤
      ENNReal.ofReal (Real.exp (-(2 * t))) * markedMod A (M t k) β := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    obtain ⟨U, TU, q', kk, hTU, hT, hK⟩ := hray t ht
    obtain ⟨π, hπt⟩ := hπ t ht
    rw [hb]
    exact tsum_liftedCylinder_le_exp_markedMod hf hsing hA (hc t ht) hTU hT hK hU₀ p₀
      (fun _ h => h) hD₀ β hβe hβp hπt D (countedCylinderImages_pairwiseDisjoint hq hno hcov)
      countedCylinder_core
  change Tendsto (fun t => ENNReal.ofReal (Real.exp (-(2 * t))) * markedMod A (M t k) β) atTop (𝓝 B)
  rw [← hb]
  exact tendsto_markedMod_of_densities_eventually (fun t => M t k) β ENNReal.toReal_nonneg hlow hdens

end Thurston
