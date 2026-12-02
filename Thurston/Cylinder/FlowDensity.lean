module

public import Thurston.Cylinder.DyadicWeight

@[expose] public section

/-! # The combined flow density with its chosen weight (step 3c; Q0002 step L3)

Manuscript: "Take the central transversals of a countable cover by regular rectangles. Multiply
their respective densities by positive constants sufficiently small that the sum has norm at most
`η`." Here the combination is a supremum `ρ = ⨆_n c_n ρ_n` of the dyadic densities `ρ_n` of the
transversals (`exists_countable_transversals`, `exists_dyadic_density`,
`exists_weights_iSup_area_le`), and the chosen weight is `w = ⨆_n c_n w_n` with the dyadic weights
`w_n` (`dyadicWeight`).

* `exists_flowDensity`: `ρ` is a density of area `≤ η`; `w` is lower semicontinuous with `w σ ≤ ρ`
  at every point of every chart; `w ≥ c_n 2^{-j} |q|^{1/2}/σ` on `W_{n,j}`; and every bi-infinite
  trajectory through a good point of the `n`-th transversal stays in `W_{n,j}` for
  `|t| < 2^{j+1}`.
-/

open Set Filter Topology LiZhongQC Complex
open scoped ENNReal Manifold ContDiff

noncomputable section

namespace Thurston

universe u

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
  {ψ : PartitionOfUnity Y Y}

/-- **The combined flow density (step 3c) with its chosen weight.** -/
theorem exists_flowDensity [T2Space Y] [SecondCountableTopology Y]
    (hψ : ψ.IsSubordinate fun i => (chartAt ℂ i).source) {q : Y → ℂ → ℂ} (hq : IsHolQuadDiff q)
    (hq0 : ∃ p : Y, q p (chartAt ℂ p p) ≠ 0) {x : ℕ → Y} {P : ℕ → Set Y}
    (hP : IsChartPartition Y x P) {η : ℝ≥0∞} (hη : η ≠ 0) :
    ∃ (G : ℕ → ℂ → Y) (r : ℕ → ℝ) (W : ℕ → ℕ → Set Y) (c : ℕ → ℝ≥0∞)
      (ρ : Y → ℂ → ℝ≥0∞) (w : Y → ℝ≥0∞),
      (∀ n, 0 < r n ∧ ∀ u ∈ rect (-r n) (r n) (-r n) (r n), s26v_a_IsNatAt q (G n) u) ∧
      (∀ p : Y, q p (chartAt ℂ p p) ≠ 0 → ∃ n, p ∈ G n '' rect (-r n) (r n) (-r n) (r n)) ∧
      IsDensityFamily ρ ∧ densityArea ρ ≤ η ∧ LowerSemicontinuous w ∧
      (∀ (y : Y) (z : ℂ), z ∈ (chartAt ℂ y).target →
        w ((chartAt ℂ y).symm z) * bgDensity ψ y z ≤ ρ y z) ∧
      (∀ n, c n ≠ 0 ∧ c n ≤ 1) ∧
      (∀ n j, ∀ p ∈ W n j, c n * ENNReal.ofReal (((2 : ℝ) ^ j)⁻¹ * qRatio ψ q p) ≤ w p) ∧
      (∀ n j, ∀ y : ℝ, |y| < r n → G n (y * I) ∉ s26v_E q → ∀ γ : C(ℝ, Y), s26v_IsTraj q γ →
        γ 0 = G n (y * I) → ∀ t ∈ Ioo (-(2 : ℝ) ^ (j + 1)) ((2 : ℝ) ^ (j + 1)), γ t ∈ W n j) ∧
      ρ = (fun y z => ⨆ n, c n * dyadicDensity q (W n) y z) := by
  classical
  obtain ⟨p₀, hp₀⟩ := hq0
  have : Nonempty Y := ⟨p₀⟩
  obtain ⟨T, G, r, hTc, hTnat, hTcov⟩ := exists_countable_transversals hq
  have hTne : T.Nonempty := by
    obtain ⟨k, hk, -⟩ := hTcov p₀ hp₀
    exact ⟨k, hk⟩
  obtain ⟨e, he⟩ := hTc.exists_eq_range hTne
  have heT : ∀ n, e n ∈ T := fun n => by rw [he]; exact mem_range_self n
  choose W hWo hWd hWa hWtraj using fun n =>
    exists_dyadic_density hq (hTnat _ (heT n)).1 (hTnat _ (heT n)).2 ⟨x, P, hP⟩
  obtain ⟨c, hc0, hc1, hd, ha⟩ := exists_weights_iSup_area_le hWd
    (fun n => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hWa n)) ⟨x, P, hP⟩ hη
  have hct : ∀ n, c n ≠ ⊤ := fun n => ne_top_of_le_ne_top ENNReal.one_ne_top (hc1 n)
  refine ⟨fun n => G (e n), fun n => r (e n), W, c,
    fun y z => ⨆ n, c n * dyadicDensity q (W n) y z,
    fun p => ⨆ n, c n * dyadicWeight ψ q (W n) p,
    fun n => hTnat _ (heT n), ?_, hd, ha, ?_, ?_, fun n => ⟨hc0 n, hc1 n⟩, ?_,
    fun n => hWtraj n, rfl⟩
  · intro p hp
    obtain ⟨k, hk, hpk⟩ := hTcov p hp
    rw [he] at hk
    obtain ⟨n, rfl⟩ := hk
    exact ⟨n, hpk⟩
  · exact lowerSemicontinuous_iSup fun n =>
      (ENNReal.continuous_const_mul (hct n)).comp_lowerSemicontinuous
        (lowerSemicontinuous_dyadicWeight hψ hq (hWo n)) fun a b h => mul_le_mul' le_rfl h
  · intro y z hz
    have hσ : bgDensity ψ y z = ENNReal.ofReal (bgCoeff ψ y z) := indicator_of_mem hz _
    rw [ENNReal.iSup_mul, hσ]
    refine iSup_mono fun n => ?_
    rw [mul_assoc]
    gcongr
    exact dyadicWeight_mul_le hψ hq (W n) hz
  · intro n j p hp
    refine le_trans ?_ (le_iSup (fun n => c n * dyadicWeight ψ q (W n) p) n)
    gcongr
    exact le_dyadicWeight q (W n) hp

end Thurston
