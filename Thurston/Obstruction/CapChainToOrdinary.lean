module

public import Thurston.Levy.MarkedCapModels
public import Thurston.Levy.CapChainDisjointness
public import Thurston.Obstruction.MarkedLevyToOrdinary

@[expose] public section

/-! # From the cylinder-free cap chain to an ordinary Thurston obstruction -/

open Set Filter Function SurfaceDynamics LiZhongQC
open scoped Manifold ContDiff Topology

noncomputable section

namespace Thurston

/-- The marked cap chain yields a cyclic list of distinct classes
joined by degree-one lifts. The geometry and disjointness are needed
only for the finite segment specified by the degree bound. -/
theorem hasLevyCycle_of_meromorphic_cap_chain
    {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    {f : LocalMap S} {A : Finset S}
    (hf : Continuous f.map) (hsing : f.singularValues ⊆ (A : Set S))
    (hA : ∀ x : f.source, (x : S) ∈ (A : Set S) → f.map x ∈ (A : Set S))
    (β : ℕ → CurveRep A) (q : ℕ → ℂ → ℂ) (d : ℕ → ℕ) (m : ℕ → ℤ)
    {r D : ℕ} (hpack : CurveClassPackingBound A r)
    (hbase : ∀ j ≤ r * (1 + Nat.log 2 D), loopInt (β j).loop (β 0).loop = 0)
    (hlift : ∀ j < r * (1 + Nat.log 2 D), ∃ L : GeometricLiftsInClass hA 1 (β (j + 1)) (β j),
      L.1.choose.degree = d j)
    (hpos : ∀ j < r * (1 + Nat.log 2 D), 0 < d j)
    (hq : ∀ j < r * (1 + Nat.log 2 D), MeromorphicAt (q j) 0)
    (hm : ∀ j ≤ r * (1 + Nat.log 2 D), meromorphicOrderAt (q j) 0 = (m j : WithTop ℤ))
    (hsimple : ∀ j ≤ r * (1 + Nat.log 2 D), -1 ≤ m j)
    (hmodel : ∀ j < r * (1 + Nat.log 2 D), ∃ c : ℂ, c ≠ 0 ∧
      q (j + 1) =ᶠ[𝓝[≠] (0 : ℂ)]
        fun z => c * (q j (z ^ d j) * deriv (fun w : ℂ => w ^ d j) z ^ 2))
    {ι : Type*} (B : Finset ι) (u : ι → ℤ) {χ C : ℤ}
    (hχ : χ ≤ 1) (hC : C ≤ (D : ℤ) - 2)
    (hB : ∀ j ∈ B, 1 ≤ u j) (hturn : ∑ j ∈ B, u j = 2 * χ + C)
    {b : ι} (hb : b ∈ B) (hu : u b = m (r * (1 + Nat.log 2 D)) + 2) :
    HasLevyCycle hA := by
  let N := r * (1 + Nat.log 2 D)
  have hL (j : ℕ) (hj : j < N) : Nonempty (GeometricLiftsInClass hA 1 (β (j + 1)) (β j)) := by
    obtain ⟨L, -⟩ := hlift j hj
    exact ⟨L⟩
  have hPair := loopInt_eq_zero_of_marked_cap_chain hA hf hsing β hL hbase
  let γ (j : ℕ) := β (min j N)
  have hd (i j : ℕ) : loopInt (γ i).loop (γ j).loop = 0 :=
    hPair _ (min_le_right _ _) _ (min_le_right _ _)
  have hlift' (j : ℕ) (hj : j < N) : ∃ L : GeometricLiftsInClass hA 1 (γ (j + 1)) (γ j),
      L.1.choose.degree = d j := by
    have hj₁ : j + 1 ≤ N := hj
    change ∃ L : GeometricLiftsInClass hA 1 (β (min (j + 1) N)) (β (min j N)),
      L.1.choose.degree = d j
    rw [min_eq_left hj₁, min_eq_left hj.le]
    exact hlift j hj
  exact hasLevyCycle_of_meromorphic_cap_models hA γ q d m hpack hd hlift' hpos hq hm
    hsimple hmodel B u hχ hC hB hturn hb hu

/-- The meromorphic cap models, the winding bound and zero
intersection with the base cap give an ordinary obstruction.
All disjointness and analytic conditions on the cap chain are needed
only for the finite segment specified by the degree bound. -/
theorem hasThurstonObstruction_of_meromorphic_cap_chain
    {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
    [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    {f : LocalMap S} {A : Finset S}
    (hf : Continuous f.map) (hsing : f.singularValues ⊆ (A : Set S))
    (hA : ∀ x : f.source, (x : S) ∈ (A : Set S) → f.map x ∈ (A : Set S))
    {M : ℕ → MarkedStructure S} (hc : IsPullbackChain f M 1)
    (p₀ : puncturedOpens ((M 0).markImage A))
    {π : ℂ → (M 1).carrier} (hπ : MS.IsHoloDiscCover ((M 1).markImage A : Set _) π)
    (hmod : ∀ β : CurveRep A, markedMod A (M 0) β.loop ≠ 0)
    (β : ℕ → CurveRep A) (q : ℕ → ℂ → ℂ) (d : ℕ → ℕ) (m : ℕ → ℤ)
    {r D : ℕ} (hpack : CurveClassPackingBound A r)
    (hbase : ∀ j ≤ r * (1 + Nat.log 2 D), loopInt (β j).loop (β 0).loop = 0)
    (hlift : ∀ j < r * (1 + Nat.log 2 D), ∃ L : GeometricLiftsInClass hA 1 (β (j + 1)) (β j),
      L.1.choose.degree = d j)
    (hpos : ∀ j < r * (1 + Nat.log 2 D), 0 < d j)
    (hq : ∀ j < r * (1 + Nat.log 2 D), MeromorphicAt (q j) 0)
    (hm : ∀ j ≤ r * (1 + Nat.log 2 D), meromorphicOrderAt (q j) 0 = (m j : WithTop ℤ))
    (hsimple : ∀ j ≤ r * (1 + Nat.log 2 D), -1 ≤ m j)
    (hmodel : ∀ j < r * (1 + Nat.log 2 D), ∃ c : ℂ, c ≠ 0 ∧
      q (j + 1) =ᶠ[𝓝[≠] (0 : ℂ)]
        fun z => c * (q j (z ^ d j) * deriv (fun w : ℂ => w ^ d j) z ^ 2))
    {ι : Type*} (B : Finset ι) (u : ι → ℤ) {χ C : ℤ}
    (hχ : χ ≤ 1) (hC : C ≤ (D : ℤ) - 2)
    (hB : ∀ j ∈ B, 1 ≤ u j) (hturn : ∑ j ∈ B, u j = 2 * χ + C)
    {b : ι} (hb : b ∈ B) (hu : u b = m (r * (1 + Nat.log 2 D)) + 2) :
    HasThurstonObstruction hA := by
  obtain ⟨g, hg, c, -, hLevy⟩ := hasLevyCycle_of_meromorphic_cap_chain hf hsing hA β q d m hpack
    hbase hlift hpos hq hm hsimple hmodel B u hχ hC hB hturn hb hu
  exact hasThurstonObstruction_of_levyFamily_of_markedChain hf hsing hA hc p₀ hπ hmod
    hpack c cyclicPredecessor ⟨0, hg⟩ hLevy

end Thurston
