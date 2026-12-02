module

public import Thurston.Foliation.Basic

@[expose] public section

/-! # The cylinder weight inequality (`eq:cylinder-weight`, abstract form)

Let `γ` be the core class of a cylinder of `G` with weight `w`, so that `w · i(γ, β) ≤ i(G, β)` for
every simple class `β`. Take modulus duality for the curve `γ`, `N_m(γ)² · Mod_m(γ) = 1`
(Kerckhoff/Jenkins–Strebel; the blueprint check "`N_X(α)² = 1/Mod_X(α)`"), as a hypothesis. Then:

* `sq_le_normSq_mul_mod`: `w² ≤ N_m(G)² · Mod_m(γ)`.
* `sq_le_mul_mod_of_ray_bound`: with the ray bound `N_{m_t}(G)² ≤ C e^{-2t}` (`eq:ray-bound`),
  `w² ≤ C e^{-2t} Mod_{m_t}(γ)`. This is `Mod_{σ^k X_t}(γ) ≥ w² e^{2t}/C`, i.e.
  `eq:cylinder-weight`.
-/

universe u

open scoped ENNReal NNReal Manifold ContDiff

noncomputable section

namespace Thurston

variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S}

/-- **`w² ≤ N(G)² Mod(γ)`** from monotonicity of `N` and modulus duality for `γ`. -/
theorem sq_le_normSq_mul_mod (m : MarkedStructure S) (γ : SimpleClass A)
    (G : SimpleClass A → ℝ≥0∞) (w : ℝ≥0) (hG : ∀ β, (w : ℝ≥0∞) * weightedCurve A 1 γ β ≤ G β)
    (hdual : normSq m (weightedCurve A 1 γ) * SimpleClass.mod m γ = 1) :
    (w : ℝ≥0∞) ^ 2 ≤ normSq m G * SimpleClass.mod m γ := by
  calc (w : ℝ≥0∞) ^ 2 = (w : ℝ≥0∞) ^ 2 * (normSq m (weightedCurve A 1 γ) * SimpleClass.mod m γ) := by
        rw [hdual, mul_one]
    _ = ((w : ℝ≥0∞) ^ 2 * normSq m (weightedCurve A 1 γ)) * SimpleClass.mod m γ := by ring
    _ ≤ normSq m G * SimpleClass.mod m γ := by
        gcongr; exact Norm'.sq_mul_normSq_le m hG

/-- **`eq:cylinder-weight`**: with the ray bound `N_{m_t}(G)² ≤ C e^{-2t}`,
`w² ≤ C e^{-2t} Mod_{m_t}(γ)`. -/
theorem sq_le_mul_mod_of_ray_bound (m : MarkedStructure S) (γ : SimpleClass A)
    (G : SimpleClass A → ℝ≥0∞) (w : ℝ≥0) (hG : ∀ β, (w : ℝ≥0∞) * weightedCurve A 1 γ β ≤ G β)
    (hdual : normSq m (weightedCurve A 1 γ) * SimpleClass.mod m γ = 1) {C : ℝ≥0∞} {t : ℝ}
    (hray : normSq m G ≤ C * ENNReal.ofReal (Real.exp (-(2 * t)))) :
    (w : ℝ≥0∞) ^ 2 ≤ C * ENNReal.ofReal (Real.exp (-(2 * t))) * SimpleClass.mod m γ :=
  (sq_le_normSq_mul_mod m γ G w hG hdual).trans (by gcongr)

end Thurston
