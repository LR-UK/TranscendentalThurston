module

public import Thurston.Obstruction.LevySpectral
public import Thurston.Obstruction.MarkedMatrixFinite
public import Thurston.Obstruction.ConnectedThurstonCriterion

@[expose] public section

/-! # A Levy family gives the actual ordinary obstruction for the marked map -/

open Set Function SurfaceDynamics LiZhongQC
open scoped Manifold ContDiff ENNReal
noncomputable section

namespace Thurston

open LZBridge

/-- For the original quasiregular reference map, a Levy family yields the
ordinary geometric obstruction by evaluating matrix entries on the
holomorphic marked pullback. -/
theorem hasThurstonObstruction_of_levyFamily_of_markedChain
    {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
    [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    {f : LocalMap S} {A : Finset S}
    (hf : Continuous f.map) (hsing : f.singularValues ⊆ (A : Set S))
    (hA : ∀ x : f.source, (x : S) ∈ (A : Set S) → f.map x ∈ (A : Set S))
    {M : ℕ → MarkedStructure S} (hc : IsPullbackChain f M 1)
    (p₀ : puncturedOpens ((M 0).markImage A))
    {π : ℂ → (M 1).carrier} (hπ : MS.IsHoloDiscCover ((M 1).markImage A : Set _) π)
    (hpos : ∀ β : CurveRep A, markedMod A (M 0) β.loop ≠ 0)
    {r : ℕ} (hpack : CurveClassPackingBound A r)
    {τ : Type*} (b : τ → CurveRep A) (next : τ → τ) (a : τ) (hLevy : IsLevyFamily hA b next) :
    HasThurstonObstruction hA := by
  classical
  have hfin (α β : CurveRep A) :
      (∑' L : GeometricLiftsInClass hA 1 α β, ((L.1.choose.degree : ℕ) : ℝ≥0∞)⁻¹) ≠ ⊤ := by
    obtain ⟨D, hD⟩ := exists_annulus_of_curveMod_ne_zero (hpos β)
    exact (tsum_inv_degree_geometricLiftsInClass_lt_top_of_markedChain hf hsing hA hc p₀ hπ α β D hD).ne
  obtain ⟨F, -, hstable, hfinite, hρ⟩ :=
    exists_ordinary_obstruction_of_levyFamily_of_finite_entries hf hsing hA hfin hpack b next a hLevy
  exact ⟨_, F, Classical.decEq _, cylinderDescendantRep hA b, hstable, hfinite, hρ⟩

end Thurston
