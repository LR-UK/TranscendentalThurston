module

public import Thurston.Levy.PuncturedEndTower
public import Thurston.Levy.PowerCapCorePreimage
public import Thurston.Levy.PuncturedCoreCollar

@[expose] public section

/-! # The common finite cuts of the aligned limiting covers -/

open Set Filter Function Metric Topology TauCeti
open scoped ContDiff Manifold
noncomputable section
namespace Thurston

universe u

/-- The cut regions at every level are compact path-connected cores.
The same radii make the cores and their interiors exact preimages
under every adjacent power projection. -/
theorem punctured_cap_tower_core_geometry
    {n : ℕ} {X : Fin (n + 1) → Type u} [∀ j, TopologicalSpace (X j)]
    [∀ j, T2Space (X j)] [∀ j, PathConnectedSpace (X j)] [∀ j, ChartedSpace ℂ (X j)]
    [∀ j, IsManifold 𝓘(ℂ) ω (X j)]
    (D : ∀ j, PuncturedEndAtlas (X j))
    (p : ∀ j : Fin n, X j.succ → X j.castSucc) (hp : ∀ j, IsCoveringMap (p j))
    (κ : ∀ j : Fin n, (D j.succ).Index → (D j.castSucc).Index)
    (d : ∀ j : Fin n, (D j.succ).Index → ℕ) (hd : ∀ j i, 0 < d j i)
    (hPow : ∀ (j : Fin n) i z, p j ((D j.succ).cap i z) =
      (D j.castSucc).cap (κ j i) (puncturedDiscPow (hd j i).ne' z))
    (hCover : ∀ (j : Fin n) y, p j y ∈ ⋃ i, range ((D j.castSucc).cap i) →
      ∃ i, y ∈ range ((D j.succ).cap i))
    (r : ∀ j, (D j).Index → ℝ) (hr : ∀ j i, 0 < r j i) (hr₁ : ∀ j i, r j i < 1)
    (hRoot : ∀ (j : Fin n) i, r j.succ i ^ d j i = r j.castSucc (κ j i)) :
    let K (j) := (⋃ i, (D j).cap i '' {z | ‖(z : ℂ)‖ < r j i})ᶜ
    (∀ j, IsCompact (K j) ∧ IsPathConnected (K j)) ∧
    ∀ j : Fin n, (p j) ⁻¹' K j.castSucc = K j.succ ∧
      (p j) ⁻¹' interior (K j.castSucc) = interior (K j.succ) := by
  intro K
  refine ⟨?_, ?_⟩
  · intro j
    let A := D j
    let : Finite A.Index := A.index_finite
    let : CompactSpace (PunctureFilling A.cap) := A.compact_filling
    let : T2Space (PunctureFilling A.cap) := A.hausdorff_filling
    have h : ∀ᶠ s : ℝ in 𝓝 0, ∀ i, s < r j i :=
      Filter.eventually_all.2 fun i => Iio_mem_nhds (hr j i)
    obtain ⟨s, hs, hsr⟩ := Metric.eventually_nhds_iff_ball.1 h
    have hHalf : s / 2 ∈ ball (0 : ℝ) s := by
      rw [mem_ball_zero_iff, Real.norm_of_nonneg (half_pos hs).le]
      exact half_lt_self hs
    exact isCompact_isPathConnected_core_of_punctured_caps A.cap A.embedding A.disjoint
      (r j) (hr j) (hr₁ j) (half_pos hs) (fun i => (hsr _ hHalf i).le)
  · intro j
    have hK : (p j) ⁻¹' K j.castSucc = K j.succ :=
      preimage_punctured_cap_core_eq_of_power_models (D j.succ).cap (D j.castSucc).cap
        (fun i => ((D j.castSucc).embedding i).injective) (D j.castSucc).disjoint
        (κ j) (d j) (hd j) (hPow j) (hCover j) (r j.castSucc) (r j.succ)
        (fun i => (hr j.succ i).le) (hRoot j)
    refine ⟨hK, ?_⟩
    rw [(hp j).isOpenMap.preimage_interior_eq_interior_preimage (hp j).continuous, hK]

end Thurston
