module

public import Thurston.Cylinder.CylinderWeight
public import Thurston.Obstruction.SpectralPowers

@[expose] public section

/-! # `thm:cylinder-obstruction` from the cylinder asymptotics (Stage 5.4, assembly)

Let `M k t` be the marked surfaces `σ^k X_t` on the ray, `T` the Thurston matrix of the stable
multicurve of cores and essential descendants (indexed by `n`), `mv` the original moduli, and `γ` an
original core of weight `w > 0` in the generalised obstruction `G`.

**Theorem** (`one_le_spectralRadius_of_cylinders`). Assume:
- `hlim` — `prop:cylinder-asymptotic` with the lift count: for `k ≥ 1`,
  `e^{-2t} Mod_{M k t}(γ) → (T^k mv)_γ`. This is a manuscript proposition; its lower half is
  `exists_marked_tsum_le`.
- `hfin` — `Mod_{M k t}(γ) < ∞`.
- `hdual` — modulus duality for `γ` on each `M k t` (classical input).
- `hray` — the ray bound `N_{M k t}(G)² ≤ C e^{-2t}` for `k ≥ 1`, `t ≥ 0` (`eq:ray-bound`).

Then the spectral radius of `T` is at least one.

**Proof.** `eq:cylinder-weight` (`sq_le_mul_mod_of_ray_bound`) gives
`e^{-2t} Mod_{M k t}(γ) ≥ w²/C` for all `k ≥ 1`, `t ≥ 0`. Conclude with
`one_le_spectralRadius_of_tendsto`.
-/

universe u

open Filter Topology
open scoped ENNReal NNReal Manifold ContDiff

noncomputable section

namespace Thurston

variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S}

/-- **`thm:cylinder-obstruction`, assembled from the cylinder asymptotics.** -/
theorem one_le_spectralRadius_of_cylinders {n : Type*} [Fintype n] [DecidableEq n]
    (T : Matrix n n ℝ) (mv : n → ℝ) (i : n) (M : ℕ → ℝ → MarkedStructure S) (γ : SimpleClass A)
    (G : SimpleClass A → ℝ≥0∞) (w : ℝ≥0) (hw : 0 < w)
    (hG : ∀ β, (w : ℝ≥0∞) * weightedCurve A 1 γ β ≤ G β) {C : ℝ≥0∞} (hC0 : C ≠ 0) (hCt : C ≠ ⊤)
    (hdual : ∀ k t, normSq (M k t) (weightedCurve A 1 γ) * SimpleClass.mod (M k t) γ = 1)
    (hray : ∀ k : ℕ, 1 ≤ k → ∀ t : ℝ, 0 ≤ t →
      normSq (M k t) G ≤ C * ENNReal.ofReal (Real.exp (-(2 * t))))
    (hfin : ∀ k t, SimpleClass.mod (M k t) γ ≠ ⊤)
    (hlim : ∀ k : ℕ, 1 ≤ k → Tendsto
      (fun t => (ENNReal.ofReal (Real.exp (-(2 * t))) * SimpleClass.mod (M k t) γ).toReal)
      atTop (𝓝 (((T ^ k).mulVec mv) i))) :
    1 ≤ spectralRadius ℂ (T.map (↑) : Matrix n n ℂ) := by
  set c : ℝ≥0∞ := (w : ℝ≥0∞) ^ 2 / C with hc
  have hct : c ≠ ⊤ := ENNReal.div_ne_top (by simp) hC0
  have hc0 : 0 < c.toReal := by
    refine ENNReal.toReal_pos ?_ hct
    exact (ENNReal.div_pos (pow_ne_zero 2 (by exact_mod_cast hw.ne')) hCt).ne'
  refine one_le_spectralRadius_of_tendsto mv i hc0
    (fun k t => (ENNReal.ofReal (Real.exp (-(2 * t))) * SimpleClass.mod (M k t) γ).toReal)
    hlim fun k hk t ht => ?_
  have h := sq_le_mul_mod_of_ray_bound (M k t) γ G w hG (hdual k t) (hray k hk t ht)
  have hfin' : ENNReal.ofReal (Real.exp (-(2 * t))) * SimpleClass.mod (M k t) γ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin k t)
  refine ENNReal.toReal_mono hfin' ?_
  rw [hc, ENNReal.div_le_iff hC0 hCt, mul_comm, ← mul_assoc]
  exact h

end Thurston
