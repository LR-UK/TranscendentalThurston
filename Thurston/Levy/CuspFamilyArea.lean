module

public import Thurston.Levy.FiniteAreaCusp

@[expose] public section

/-! # Simultaneous small-area bounds for finitely many marked cusps -/

open Set Metric MeasureTheory LiZhongQC
open scoped ENNReal ContDiff Manifold
noncomputable section

namespace Thurston

/-- The same small-circle radius works on every chart of a finite
cusp family and at every time, under a common unit area bound. -/
theorem exists_radius_small_cusp_union
    {I : Type*} [Finite I] {Y : ℕ → Type*}
    [∀ n, TopologicalSpace (Y n)] [∀ n, ChartedSpace ℂ (Y n)]
    [∀ n, IsManifold 𝓘(ℂ) ω (Y n)] [∀ n, SecondCountableTopology (Y n)] [∀ n, Nonempty (Y n)]
    [∀ n, MeasurableSpace (Y n)] [∀ n, BorelSpace (Y n)]
    (q : ∀ n, Y n → ℂ → ℂ) (hq : ∀ n, IsHolQuadDiff (q n)) (hunit : ∀ n, quadDiffNorm (q n) ≤ 1)
    {R : ℝ} (hR : 0 < R) (e : ∀ i : I, ∀ n, ℂ → Y n)
    (he : ∀ i n z, z ∈ ball (0 : ℂ) R \ {0} → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (e i n) z)
    (hei : ∀ i n, InjOn (e i n) (ball (0 : ℂ) R \ {0}))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u : ℝ, 0 < u ∧ u ≤ R / 4 ∧
      ∀ n, quadAreaMeasure (q n) (⋃ i, e i n '' (ball (0 : ℂ) u \ {0})) < ENNReal.ofReal ε := by
  classical
  letI : Fintype I := Fintype.ofFinite I
  let N : ℝ := Fintype.card I
  have hN : 0 ≤ N := Nat.cast_nonneg _
  let u := min (R / 4) (ε * R / (32 * (N + 1)))
  have hu : 0 < u := lt_min (by positivity) (div_pos (mul_pos hε hR) (by positivity))
  have huR : u ≤ R / 4 := min_le_left _ _
  have hCoeff : N * (16 * u / R) < ε := by
    have h := min_le_right (R / 4) (ε * R / (32 * (N + 1)))
    change u ≤ _ at h
    have hA : 32 * (N + 1) * u ≤ ε * R := by
      simpa only [mul_comm] using (le_div_iff₀ (show 0 < 32 * (N + 1) by positivity)).1 h
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hR).2
    have hpos : 0 < 16 * (N + 2) * u := by positivity
    nlinarith
  refine ⟨u, hu, huR, fun n => ?_⟩
  have hnfin : quadDiffNorm (q n) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hunit n)
  calc quadAreaMeasure (q n) (⋃ i, e i n '' (ball (0 : ℂ) u \ {0})) ≤
      ∑' i, quadAreaMeasure (q n) (e i n '' (ball (0 : ℂ) u \ {0})) := measure_iUnion_le _
    _ ≤ ∑' _ : I, ENNReal.ofReal (16 * u / R) := by
      apply ENNReal.tsum_le_tsum
      intro i
      exact (quadAreaMeasure_punctured_cusp_image_le_of_finite (hq n) hnfin hR hu huR
        (he i n) (hei i n)).trans (by simpa using mul_le_mul' le_rfl (hunit n))
    _ = ENNReal.ofReal (N * (16 * u / R)) := by
      simp [N, ENNReal.ofReal_mul hN, nsmul_eq_mul]
    _ < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε).2 hCoeff

end Thurston
