module

public import Thurston.Cylinder.OriginalCylinderFamily

@[expose] public section

/-! # The actual marked ray asymptotic with the geometric lift count -/

open Set Filter Function Topology LiZhongQC
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

open LZBridge

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S]
  [CompactSpace S] [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  {f : SurfaceDynamics.LocalMap S} {A : Finset S}

/-- On the actual marked pullback ray, the normalised modulus tends to the
depth-`k` degree-weighted sum in the original marking. -/
theorem tendsto_geometric_cylinder_sum
    (hf : Continuous f.map) (hsing : f.singularValues ⊆ (A : Set S))
    (hA : ∀ x : f.source, (x : S) ∈ (A : Set S) → f.map x ∈ (A : Set S))
    (hcount : ((f.source : Set S) ∩ f.totalize ⁻¹' (A : Set S)).Countable)
    {M₀ : ℕ → MarkedStructure S} (M : ℝ → ℕ → MarkedStructure S) {k : ℕ}
    (hc₀ : IsPullbackChain f M₀ k) (hc : ∀ t ≥ 0, IsPullbackChain f (M t) k)
    (p₀ : puncturedOpens ((M₀ 0).markImage A))
    {q : puncturedOpens ((M₀ 0).markImage A) → ℂ → ℂ} (hq : IsHolQuadDiff q)
    (hqne : q ≠ 0) (hfin : quadDiffNorm q ≠ ⊤) (hnull : IsAreaNull (s26v_E (-q)))
    (hray : ∀ t ≥ 0, ∃ (U : TopologicalSpace.Opens (M t 0).carrier)
      (TU : puncturedOpens ((M₀ 0).markImage A) ≃ₜ U) (q' : U → ℂ → ℂ) (kk : ℝ),
      (∀ x : puncturedOpens ((M₀ 0).markImage A), ((TU x : U) : (M t 0).carrier) =
        ((M₀ 0).marking.symm.trans (M t 0).marking) x) ∧
      IsTeichmullerMap TU q q' kk ∧ (1 + kk) / (1 - kk) = Real.exp (2 * t))
    {πbase : ℂ → (M₀ 0).carrier}
    (hπbase : MS.IsHoloDiscCover ((M₀ 0).marking '' (A : Set S)) πbase)
    {π₀ : ℂ → (M₀ k).carrier} (hπ₀ : MS.IsHoloDiscCover ((M₀ k).markImage A : Set _) π₀)
    (hπ : ∀ t ≥ 0, ∃ π : ℂ → (M t k).carrier, MS.IsHoloDiscCover ((M t k).markImage A : Set _) π)
    [MeasurableSpace (M₀ k).carrier] [BorelSpace (M₀ k).carrier]
    {x : ℕ → (M₀ k).carrier} {P : ℕ → Set (M₀ k).carrier} (hP : IsChartPartition _ x P)
    {x₀ : ℕ → puncturedOpens ((M₀ 0).markImage A)}
    {P₀ : ℕ → Set (puncturedOpens ((M₀ 0).markImage A))} (hP₀ : IsChartPartition _ x₀ P₀)
    {ψ : PartitionOfUnity (M₀ k).carrier (M₀ k).carrier}
    (hψ : ψ.IsSubordinate fun i => (chartAt ℂ i).source)
    {τ : Type*} (D : OriginalCylinderFamily (M₀ 0) A q τ) (α : CurveRep A) :
    Tendsto (fun t => ENNReal.ofReal (Real.exp (-(2 * t))) *
      SimpleClass.mod (M t k) (Quotient.mk _ α)) atTop
      (𝓝 (∑' L : Σ j : τ, GeometricLiftsInClass hA k α (D.core j),
        ENNReal.ofReal (((D.chart L.1).w / (D.chart L.1).ℓ) / L.2.1.choose.degree))) := by
  classical
  let U := puncturedOpens ((M₀ 0).markImage A)
  have hUc : (U : Set (M₀ 0).carrier) ⊆ ((M₀ 0).marking '' (A : Set S))ᶜ := by
    rw [← Finset.coe_image]
    exact fun _ h => h
  have hU y (hy : y ∈ compDomain f (A : Set S) M₀ k) := compMap_mem_markedPunctured M₀ k hy
  letI : ConnectedSpace U := LZBridge.connectedSpace_puncturedOpens ((M₀ 0).markImage A)
  have h := tendsto_cylinder_asymptotic_ray hf hsing hA hcount M hc₀ hc hUc hU
    p₀ hq hqne hfin hnull hray hπbase hπ₀ hπ hP hP₀ hψ α.loop α.simple α.essential α.nonperipheral
  have hEq := tsum_countedCylinder_mod_eq_geometric_sum hf hsing hA hc₀
    p₀ hq D hπ₀ α
  dsimp only at hEq h
  rw [hEq] at h
  exact h

end Thurston
