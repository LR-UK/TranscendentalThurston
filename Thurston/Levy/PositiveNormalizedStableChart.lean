module

public import Thurston.Levy.StableComponentBufferedCover
public import Thurston.Levy.StablePositiveDisc

@[expose] public section

/-! # A genuine normalized chart carrying positive stable compact area -/

open Set Filter Function Metric Topology MeasureTheory
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Thurston

/-- Positive projected area on the compact parts selects a single
stable component and a normalized chart on it. The chart centre
becomes the basepoint of the retained placements. -/
theorem exists_normalized_chart_of_positive_stable_components
    {J : Type*} [Finite J] {B : J → Type*}
    [∀ j, TopologicalSpace (B j)] [∀ j, ChartedSpace ℂ (B j)]
    {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)] [∀ n, T2Space (X n)]
    [∀ n, ChartedSpace ℂ (X n)] [∀ n, IsManifold 𝓘(ℂ) ω (X n)]
    [∀ n, MeasurableSpace (X n)] [∀ n, BorelSpace (X n)]
    (b : (j : J) → B j) (E : (j : J) → StableConformalPlacements (X := X) (b j))
    (K : (j : J) → Set (B j)) (hK : ∀ j, IsCompact (K j))
    (C : (n : ℕ) → Set (X n)) (μ : (n : ℕ) → Measure (X n))
    (hCover : ∀ᶠ n in atTop, C n ⊆ ⋃ j,
      (E j).place n '' ((Subtype.val : (E j).core n → B j) ⁻¹' K j))
    {m : ℝ} (hm : 0 < m) (hMass : ∀ᶠ n in atTop, ENNReal.ofReal m ≤ μ n (C n)) :
    ∃ (j : J) (a : K j) (σ : ℕ → ℕ) (hσ : StrictMono σ)
      (hIn : ∀ n, (a : B j) ∈ ((E j).alongSubsequence σ hσ).core n) (ε : ℝ),
      let P := ((E j).alongSubsequence σ hσ).rebase hIn
      let c := chartAt ℂ (a : B j) a
      let R := P.radius a
      let e n := P.chart n a
      0 < ε ∧
      ∀ n, (∀ z ∈ ball c R, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (e n) z) ∧
        InjOn (e n) (ball c R) ∧ MeasurableSet (e n '' ball c (3 * R / 4)) ∧
        ENNReal.ofReal ε ≤ μ (σ n) (e n '' ball c (3 * R / 4)) ∧
        e n c = P.place n ⟨a, P.base_mem n⟩ := by
  classical
  obtain ⟨s, hS⟩ := exists_finite_buffered_disc_cover_of_stable_components b E K hK C hCover
  let I := (j : J) × ↥(s j)
  let : Fintype I := Fintype.ofFinite I
  let a (i : I) : B i.1 := i.2
  let c (i : I) := chartAt ℂ (a i) (a i)
  let R (i : I) := (E i.1).radius (a i)
  let e (n : ℕ) (i : I) := (E i.1).chart n (a i)
  let D (n : ℕ) (i : I) := e n i '' ball (c i) (3 * R i / 4)
  have hCov : ∀ᶠ n in atTop, C n \ ∅ ⊆ ⋃ i, D n i := by
    filter_upwards [hS] with n hn
    exact sdiff_subset.trans hn.1
  have hEmpty : Tendsto (fun n => μ n ∅) atTop (𝓝 0) := by
    simp only [measure_empty, tendsto_const_nhds]
  obtain ⟨i, ε, σ, hε, hσ, hPos⟩ :=
    exists_positive_disc_of_finite_mass_cover μ C (fun _ => ∅) D hm hMass hEmpty hCov
  let E' := E i.1
  have hPosR : 0 < R i := E'.radius_pos (a i)
  have hSingleton : {c i} ⊆ ball (c i) (R i) :=
    singleton_subset_iff.2 (mem_ball_self hPosR)
  have hCentre : ∀ᶠ n in atTop, ∃ h : a i ∈ E'.core n,
      e n i (c i) = E'.place n ⟨a i, h⟩ := by
    filter_upwards [E'.coordinate_centre (a i),
      E'.coordinate_eq (a i) {c i} isCompact_singleton hSingleton] with n hAt hEq
    obtain ⟨hMap, hEq⟩ := hEq
    have hz : c i ∈ ({c i} : Set ℂ) := mem_singleton _
    refine ⟨hAt ▸ hMap hz, (hEq _ hz).symm.trans ?_⟩
    exact congrArg (E'.place n) (Subtype.ext hAt)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hσ.tendsto_atTop.eventually (hS.and hCentre))
  let τ (n : ℕ) := σ (N + n)
  have hτ : StrictMono τ := fun a b hab => hσ (Nat.add_lt_add_left hab _)
  have hProp (n : ℕ) := hN (N + n) (Nat.le_add_right _ _)
  have hIn (n : ℕ) : a i ∈ ((E i.1).alongSubsequence τ hτ).core n := (hProp n).2.choose
  refine ⟨i.1, i.2, τ, hτ, hIn, ε, hε, fun n => ?_⟩
  obtain ⟨hHol, hInj, hMeas⟩ := (hProp n).1.2 i
  exact ⟨hHol, hInj, hMeas, hPos (N + n), (hProp n).2.choose_spec⟩

end Thurston

