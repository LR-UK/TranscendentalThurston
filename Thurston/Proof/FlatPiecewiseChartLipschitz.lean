module
public import Thurston.Proof.IntervalSubdivisionLipschitz
public import Thurston.Levy.CapLoopLength
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

@[expose] public section

open Set Function Topology
open scoped Manifold ContDiff NNReal ENNReal

namespace Thurston

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

/-- Finite piecewise smooth expressions in conformal charts give
Lipschitz coordinates on every interval lying in another chart. -/
theorem exists_lipschitzOnWith_of_piecewise_smooth_charts
    (γ : ℝ → X) {n : ℕ} (τ : Fin (n + 1) → ℝ) (hτ : Monotone τ)
    (e : Fin n → OpenPartialHomeomorph X ℂ)
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X)
    (p : Fin n → ℝ → ℂ)
    (h : ∀ i, let J := Icc (τ i.castSucc) (τ i.succ)
      ContDiffOn ℝ 1 (p i) J ∧ MapsTo (p i) J (e i).target ∧
        EqOn γ ((e i).symm ∘ p i) J)
    (d : OpenPartialHomeomorph X ℂ) (hd : d ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X)
    {u v : ℝ} (hu : τ 0 ≤ u) (hv : v ≤ τ (Fin.last n))
    (hSource : MapsTo γ (Icc u v) d.source) :
    ∃ K : ℝ≥0, LipschitzOnWith K (d ∘ γ) (Icc u v) := by
  classical
  have hPiece (i : Fin n) :
      ∃ K : ℝ≥0, LipschitzOnWith K (d ∘ γ)
        (Icc (τ i.castSucc) (τ i.succ) ∩ Icc u v) := by
    let J := Icc (τ i.castSucc) (τ i.succ)
    let W := (e i).target ∩ (e i).symm ⁻¹' d.source
    have hW : IsOpen W :=
      (e i).continuousOn_symm.isOpen_inter_preimage (e i).open_target d.open_source
    have hT : DifferentiableOn ℂ (d ∘ (e i).symm) W := fun w hw =>
      (mdifferentiableAt_iff_differentiableAt.1
        (((contMDiffAt_of_mem_maximalAtlas hd hw.2).mdifferentiableAt one_ne_zero).comp _
          ((contMDiffAt_symm_of_mem_maximalAtlas (he i) hw.1).mdifferentiableAt one_ne_zero))).differentiableWithinAt
    have hT' : ContDiffOn ℝ 1 (d ∘ (e i).symm) W := by
      intro z hz
      exact ((hT.analyticAt (hW.mem_nhds hz)).restrictScalars.contDiffAt).contDiffWithinAt
    have hMaps : MapsTo (p i) (J ∩ Icc u v) W := by
      intro x hx
      refine ⟨(h i).2.1 hx.1, ?_⟩
      change ((e i).symm ∘ p i) x ∈ d.source
      rw [← (h i).2.2 hx.1]
      exact hSource hx.2
    have hDiff : ContDiffOn ℝ 1 ((d ∘ (e i).symm) ∘ p i) (J ∩ Icc u v) :=
      hT'.comp ((h i).1.mono inter_subset_left) hMaps
    obtain ⟨K, hK⟩ := hDiff.exists_lipschitzOnWith (by norm_num)
      ((convex_Icc _ _).inter (convex_Icc _ _)) (isCompact_Icc.inter isCompact_Icc)
    refine ⟨K, fun x hx y hy => ?_⟩
    change edist (d (γ x)) (d (γ y)) ≤ (K : ℝ≥0∞) * edist x y
    rw [(h i).2.2 hx.1, (h i).2.2 hy.1]
    exact hK hx hy
  choose K hK using hPiece
  let B : ℝ≥0 := Finset.univ.sup K
  exact ⟨B, lipschitzOnWith_Icc_of_subdivision τ hτ hu hv B
    (fun i => (hK i).weaken (Finset.le_sup (Finset.mem_univ i)))⟩

end Thurston

