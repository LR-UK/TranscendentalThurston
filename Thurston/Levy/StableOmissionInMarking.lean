module

public import Thurston.Levy.BufferedStableCollarArea
public import Thurston.Levy.CuspFamilyArea

@[expose] public section

/-! # Analytic control of the omitted collars and cusps in the original marking -/

open Set Filter MeasureTheory Topology Metric LiZhongQC
open scoped ENNReal ContDiff Manifold
noncomputable section

namespace Thurston

/-- A purely geometric stable cover by compact components, buffered
collars and marked cusp charts supplies the small omitted flat area
needed for mass concentration. The estimates hold after returning
the moving sets to the original marking. -/
theorem exists_stable_omission_in_marking
    {I J : Type*} [Finite I] [Finite J]
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {Y : ℕ → Type*} [∀ n, TopologicalSpace (Y n)] [∀ n, T2Space (Y n)]
    [∀ n, ChartedSpace ℂ (Y n)] [∀ n, IsManifold 𝓘(ℂ) ω (Y n)]
    [∀ n, SecondCountableTopology (Y n)] [∀ n, Nonempty (Y n)]
    [∀ n, MeasurableSpace (Y n)] [∀ n, BorelSpace (Y n)]
    (φ : ∀ n, X ≃ₜ Y n) (q : ∀ n, Y n → ℂ → ℂ)
    (hq : ∀ n, IsHolQuadDiff (q n)) (hunit : ∀ n, quadDiffNorm (q n) ≤ 1)
    (μ : Measure X) (hArea : ∀ n, Measure.map (φ n).symm (quadAreaMeasure (q n)) = μ)
    (E : ∀ i : I, ∀ n : ℕ, ConfAnnulus (Y n))
    (L : I → ℕ → ℝ) (hL : ∀ i, Tendsto (L i) atTop atTop) (hLpos : ∀ i n, 0 < L i n)
    (η : I → ℝ) (hη : ∀ i, 0 < η i)
    (hClosed : ∀ i n, closedBall (0 : ℂ) (Real.exp (L i n)) \ ball 0 1 ⊆ (E i n).dom)
    (hBuffer : ∀ i n z, ‖z‖ = 1 ∨ ‖z‖ = Real.exp (L i n) →
      closedBall z (η i * ‖z‖) ⊆ (E i n).dom)
    {R : ℝ} (hR : 0 < R) (e : ∀ j : J, ∀ n, ℂ → Y n)
    (he : ∀ j n z, z ∈ ball (0 : ℂ) R \ {0} → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (e j n) z)
    (hei : ∀ j n, InjOn (e j n) (ball (0 : ℂ) R \ {0}))
    (StableCore : (∀ n, Set (Y n)) → Prop)
    (hCover : ∀ T ≥ (1 : ℝ), ∀ u : ℝ, 0 < u → u ≤ R / 4 →
      ∃ K : ∀ n, Set (Y n), StableCore K ∧ (∀ n, IsCompact (K n)) ∧
        ∀ᶠ n in atTop, (K n)ᶜ ⊆
          (⋃ i, (E i n).e '' annulus (Real.exp T) (Real.exp (L i n - T))) ∪
          (⋃ j, e j n '' (ball (0 : ℂ) u \ {0})))
    {K₀ : ℝ≥0∞} (hK₀ : K₀ ≠ ⊤) :
    let C (T : ℝ) (n : ℕ) := (φ n).symm ''
      (⋃ i, (E i n).e '' annulus (Real.exp T) (Real.exp (L i n - T)))
    let U (n : ℕ) := (φ n).symm '' longMaximalFlatCylinderRegion (q n) K₀
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 1 ≤ T ∧
        ∀ᶠ n in atTop, μ (C T (σ n) \ U (σ n)) < ENNReal.ofReal ε) ∧
      ∀ T ≥ (1 : ℝ), ∀ ε : ℝ, 0 < ε →
        ∃ (K : ∀ n, Set (Y n)) (P : ℕ → Set X), StableCore K ∧
          (∀ n, MeasurableSet ((φ (σ n)).symm '' K (σ n))) ∧
          ∀ᶠ n in atTop, (U (σ n))ᶜ \ ((φ (σ n)).symm '' K (σ n)) ⊆
            (C T (σ n) \ U (σ n)) ∪ P n ∧ μ (P n) < ENNReal.ofReal ε := by
  intro C U
  have hMove (n : ℕ) (W : Set (Y n)) : μ ((φ n).symm '' W) = quadAreaMeasure (q n) W := by
    rw [← hArea n, (φ n).symm.measurableEmbedding.map_apply, preimage_image_eq _ (φ n).symm.injective]
  obtain ⟨σ, hσ, hOmitted⟩ :=
    exists_subseq_small_omitted_area_of_buffered_collars q hq hunit E L hL hLpos η hη hClosed hBuffer hK₀
  refine ⟨σ, hσ, ?_, ?_⟩
  · intro ε hε
    obtain ⟨T, hT, hSmall⟩ := hOmitted ε hε
    refine ⟨T, hT, ?_⟩
    filter_upwards [hSmall] with n hn
    change μ (((φ (σ n)).symm '' _) \ ((φ (σ n)).symm '' _)) < _
    rwa [← image_sdiff (φ (σ n)).symm.injective, hMove]
  · intro T hT ε hε
    obtain ⟨u, hu, huR, hSmall⟩ :=
      exists_radius_small_cusp_union q hq hunit hR e he hei hε
    obtain ⟨K, hStable, hCompact, hCover⟩ := hCover T hT u hu huR
    let P (n : ℕ) := (φ (σ n)).symm '' (⋃ j, e j (σ n) '' (ball (0 : ℂ) u \ {0}))
    refine ⟨K, P, hStable, fun n => ((φ (σ n)).symm.measurableEmbedding.measurableSet_image.2
      ((hCompact (σ n)).isClosed.measurableSet)), ?_⟩
    filter_upwards [hσ.tendsto_atTop.eventually hCover] with n hn
    refine ⟨?_, ?_⟩
    · intro x hx
      have hKx : φ (σ n) x ∉ K (σ n) := fun h => hx.2 ⟨_, h, (φ (σ n)).symm_apply_apply x⟩
      rcases hn hKx with hC | hP
      · exact Or.inl ⟨⟨_, hC, (φ (σ n)).symm_apply_apply x⟩, hx.1⟩
      · exact Or.inr ⟨_, hP, (φ (σ n)).symm_apply_apply x⟩
    · change μ ((φ (σ n)).symm '' _) < _
      rw [hMove]
      exact hSmall (σ n)

end Thurston
