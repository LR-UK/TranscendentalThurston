module

public import Thurston.Cylinder.GeometricRayLimit
public import Thurston.Obstruction.CylinderSpectralAssembly
public import Thurston.Obstruction.GeometricMatrixFinite
public import Thurston.Obstruction.MarkedMatrixFinite
public import Thurston.PartialMap.MarkedPeripheralLift

@[expose] public section

/-! # From the actual marked cylinder ray to an ordinary Thurston obstruction -/

open Set Filter Function Topology LiZhongQC
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace Thurston

open LZBridge

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S]
  [CompactSpace S] [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  {f : SurfaceDynamics.LocalMap S} {A : Finset S}

/-- The actual ray asymptotic and the serial bound on closed annular lifts
supply the geometric limits and finite entries of the ordinary matrix.
The only holomorphy used for the covering map is on the marked pullback
structures, so the reference representative may be quasiregular. -/
theorem exists_ordinary_obstruction_of_actual_cylinder_ray_of_marked_chain
    (hf : Continuous f.map) (hsing : f.singularValues ⊆ (A : Set S))
    (hA : ∀ x : f.source, (x : S) ∈ (A : Set S) → f.map x ∈ (A : Set S))
    (hcount : ((f.source : Set S) ∩ f.totalize ⁻¹' (A : Set S)).Countable)
    {M₀ : ℕ → MarkedStructure S} (M : ℝ → ℕ → MarkedStructure S)
    (hc₀ : ∀ k, IsPullbackChain f M₀ k) (hc : ∀ k t, 0 ≤ t → IsPullbackChain f (M t) k)
    (p₀ : puncturedOpens ((M₀ 0).markImage A))
    {q : puncturedOpens ((M₀ 0).markImage A) → ℂ → ℂ} (hq : IsHolQuadDiff q)
    (hqne : q ≠ 0) (hqfin : quadDiffNorm q ≠ ⊤) (hnull : IsAreaNull (s26v_E (-q)))
    (hray : ∀ t ≥ 0, ∃ (U : TopologicalSpace.Opens (M t 0).carrier)
      (TU : puncturedOpens ((M₀ 0).markImage A) ≃ₜ U) (q' : U → ℂ → ℂ) (kk : ℝ),
      (∀ x : puncturedOpens ((M₀ 0).markImage A), ((TU x : U) : (M t 0).carrier) =
        ((M₀ 0).marking.symm.trans (M t 0).marking) x) ∧
      IsTeichmullerMap TU q q' kk ∧ (1 + kk) / (1 - kk) = Real.exp (2 * t))
    {πbase : ℂ → (M₀ 0).carrier}
    (hπbase : MS.IsHoloDiscCover ((M₀ 0).marking '' (A : Set S)) πbase)
    (hπ₀ : ∀ k, ∃ π : ℂ → (M₀ k).carrier, MS.IsHoloDiscCover ((M₀ k).markImage A : Set _) π)
    (hπ : ∀ k t, 0 ≤ t →
      ∃ π : ℂ → (M t k).carrier, MS.IsHoloDiscCover ((M t k).markImage A : Set _) π)
    (hlocal : ∀ k, ∃ (x : ℕ → (M₀ k).carrier) (P : ℕ → Set (M₀ k).carrier)
      (ψ : PartitionOfUnity (M₀ k).carrier (M₀ k).carrier),
      IsChartPartition _ x P ∧ ψ.IsSubordinate fun i => (chartAt ℂ i).source)
    {x₀ : ℕ → puncturedOpens ((M₀ 0).markImage A)}
    {P₀ : ℕ → Set (puncturedOpens ((M₀ 0).markImage A))} (hP₀ : IsChartPartition _ x₀ P₀)
    {τ : Type*} (D : OriginalCylinderFamily (M₀ 0) A q τ) (j₀ : τ)
    (hcore : Injective (fun j => (Quotient.mk _ (D.core j) : SimpleClass A)))
    {r : ℕ} (hpack : CurveClassPackingBound A r)
    (hpos : ∀ β : CurveRep A, markedMod A (M₀ 0) β.loop ≠ 0)
    (w : τ → ℝ≥0) (hw : ∀ j, 0 < w j) (G : SimpleClass A → ℝ≥0∞)
    (hG : ∀ j γ, (w j : ℝ≥0∞) * weightedCurve A 1 (Quotient.mk _ (D.core j)) γ ≤ G γ)
    {C : ℝ≥0∞} (hC0 : C ≠ 0) (hCt : C ≠ ⊤)
    (hdual : ∀ k t γ, normSq (M t k) (weightedCurve A 1 γ) * γ.mod (M t k) = 1)
    (hbound : ∀ k t, 0 ≤ t → normSq (M t k) G ≤ C * ENNReal.ofReal (Real.exp (-(2 * t))))
    (hfin : ∀ k t (γ : SimpleClass A), γ.mod (M t k) ≠ ⊤) :
    let Γ := cylinderDescendantClasses hA D.core
    let c := cylinderDescendantRep hA D.core
    ∃ F : Fintype Γ,
      letI : Fintype Γ := F
      letI : DecidableEq Γ := Classical.decEq Γ
      Fintype.card Γ ≤ r ∧ IsStableCurveFamily hA c ∧
        (∀ i j, thurstonMatrixExtended hA c i j ≠ ⊤) ∧
        1 ≤ spectralRadius ℂ ((thurstonMatrix hA c).map (↑) : Matrix Γ Γ ℂ) := by
  classical
  intro Γ c
  have hentry (α β : CurveRep A) :
      (∑' L : GeometricLiftsInClass hA 1 α β, ((L.1.choose.degree : ℕ) : ℝ≥0∞)⁻¹) ≠ ⊤ := by
    obtain ⟨E, hE⟩ := exists_annulus_of_curveMod_ne_zero (hpos β)
    obtain ⟨π, hπ⟩ := hπ₀ 1
    exact (tsum_inv_degree_geometricLiftsInClass_lt_top_of_markedChain
      hf hsing hA (hc₀ 1) p₀ hπ α β E hE).ne
  suffices C : ∃ F : Fintype Γ,
      letI : Fintype Γ := F
      letI : DecidableEq Γ := Classical.decEq Γ
      Fintype.card Γ ≤ r ∧ IsStableCurveFamily hA c ∧
        1 ≤ spectralRadius ℂ ((thurstonMatrix hA c).map (↑) : Matrix Γ Γ ℂ) by
    obtain ⟨F, hcard, hstable, hρ⟩ := C
    exact ⟨F, hcard, hstable, fun i j => hentry (c i) (c j), hρ⟩
  refine exists_geometric_cylinder_obstruction hf hsing hA ?_ hpack D.core j₀ hcore
    (fun j => (D.chart j).w / (D.chart j).ℓ) (fun j => div_pos (D.chart j).hw (D.chart j).hℓ)
    w hw G hG (fun k t => M t k) hC0 hCt hdual hbound hfin ?_ ?_
  · intro k β L hβ
    obtain ⟨π, hπ⟩ := hπ₀ k
    exact not_essential_or_peripheral_of_regularIterateLift_of_markedChain
      hf hsing hA (hc₀ k) p₀ hπ L hβ
  · exact fun α β _ _ => hentry α β
  · intro k α
    obtain ⟨π₀, hπ₀k⟩ := hπ₀ k
    obtain ⟨x, P, ψ, hP, hψ⟩ := hlocal k
    borelize (M₀ k).carrier
    exact tendsto_geometric_cylinder_sum hf hsing hA hcount M (hc₀ k) (hc k)
      p₀ hq hqne hqfin hnull hray hπbase hπ₀k (hπ k) hP hP₀ hψ D α

end Thurston
