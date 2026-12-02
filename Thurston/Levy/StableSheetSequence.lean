module

public import Thurston.Levy.StableHolomorphicSheet

@[expose] public section

/-! # Moving sheet parametrisations defined on the whole sequence -/

open Set Filter Function Metric Topology
open scoped Manifold ContDiff
noncomputable section
namespace Thurston

/-- The eventual moving sheet can be chosen as a sequence, with a
holomorphic parametrisation on the fixed disc at every index. -/
theorem StableConformalPlacements.exists_holomorphic_sheet_sequence
    {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
    {X Y : ℕ → Type*}
    [∀ n, TopologicalSpace (X n)] [∀ n, ChartedSpace ℂ (X n)]
    [∀ n, IsManifold 𝓘(ℂ) ω (X n)]
    [∀ n, TopologicalSpace (Y n)] [∀ n, ChartedSpace ℂ (Y n)]
    [∀ n, IsManifold 𝓘(ℂ) ω (Y n)]
    {b : B} (E : StableConformalPlacements (X := X) b)
    (p : (n : ℕ) → Y n → X n) (hp : ∀ n, IsCoveringMap (p n))
    (hpd : ∀ n y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (p n) y)
    (a : B) {r : ℝ} (hr : 0 < r) (hrE : r < E.radius a)
    {U : Set B} (hU : IsOpen U)
    (hKU : (chartAt ℂ a).symm '' closedBall (chartAt ℂ a a) r ⊆ U)
    (s : (n : ℕ) → C(U, Y n)) (y₀ : (n : ℕ) → Y n)
    (hs : ∀ᶠ n in atTop, ∃ h : U ⊆ E.core n,
      ∀ z : U, p n (s n z) = E.place n ⟨z, h z.2⟩) :
    let D := ball (chartAt ℂ a a) r
    ∃ F : (n : ℕ) → ℂ → Y n,
      (∀ n z, z ∈ D → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (F n) z) ∧
      ∀ᶠ n in atTop, ∃ h : MapsTo (E.coordinate n a) D U,
        (∀ z (hz : z ∈ D), F n z = s n ⟨E.coordinate n a z, h hz⟩ ∧
          p n (F n z) = E.chart n a z ∧ MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (F n) z) ∧
        InjOn (F n) D := by
  classical
  intro D
  let IsSheet (n : ℕ) (F : ℂ → Y n) : Prop :=
    (∀ z ∈ D, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F z) ∧
      ∃ h : MapsTo (E.coordinate n a) D U,
        (∀ z (hz : z ∈ D), F z = s n ⟨E.coordinate n a z, h hz⟩ ∧
          p n (F z) = E.chart n a z ∧ MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F z) ∧
        InjOn F D
  have h : ∀ᶠ n in atTop, ∃ F, IsSheet n F := by
    filter_upwards [E.eventually_holomorphic_sheet_of_placed_section p hp hpd a hr hrE hU hKU s hs]
      with n hn
    obtain ⟨hD, F, hF, hπ, hHol, hInj⟩ := hn
    exact ⟨F, hHol, hD, fun z hz => ⟨hF z hz, hπ z hz, hHol z hz⟩, hInj⟩
  let F (n : ℕ) : ℂ → Y n :=
    if h : ∃ e, IsSheet n e then Classical.choose h else fun _ => y₀ n
  have hF (n : ℕ) (hn : ∃ e, IsSheet n e) : IsSheet n (F n) := by
    simpa only [F, dite_eq_left hn] using Classical.choose_spec hn
  refine ⟨F, ?_, ?_⟩
  · intro n z hz
    by_cases hn : ∃ e, IsSheet n e
    · exact (hF n hn).1 z hz
    · simp only [F, dite_eq_right hn]
      exact mdifferentiableAt_const
  · filter_upwards [h] with n hn
    exact (hF n hn).2

end Thurston
