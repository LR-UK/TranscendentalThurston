module

public import Thurston.Levy.StableCoverAtlas

@[expose] public section

/-! # Identifying the mass-carrying branch in the placed atlas -/

open Set Filter Function Metric Topology TauCeti TauCeti.UniversalCover
open scoped Manifold ContDiff
noncomputable section
namespace Thurston

/-- The based atlas uses the preselected inverse sheet on its chart
at the distinguished point. Two lifts of the same normalized chart
agree there because they start in the same sheet. -/
theorem StableCoverAtlas.eventually_base_chart_eq_selected_sheet
    {B : Type*} [TopologicalSpace B] [T2Space B] [LocallyPathConnectedSpace B]
    [SemilocallySimplyConnectedSpace B] [ChartedSpace ℂ B]
    {X Y : ℕ → Type*} [∀ n, TopologicalSpace (X n)] [∀ n, ChartedSpace ℂ (X n)]
    [∀ n, TopologicalSpace (Y n)] [∀ n, ChartedSpace ℂ (Y n)]
    [∀ n, IsManifold 𝓘(ℂ) ω (Y n)]
    {b : B} {H : Subgroup (FundamentalGroup B b)}
    {E : StableConformalPlacements (X := X) b} {p : (n : ℕ) → Y n → X n}
    (A : StableCoverAtlas E H p) (hp : ∀ n, IsCoveringMap (p n))
    (e : (n : ℕ) → p n ⁻¹' {E.place n ⟨b, E.base_mem n⟩})
    (ha : A.a 0 = (SubgroupQuotient.basepointFiber b H : SubgroupQuotient b H))
    (hA : ∀ᶠ n in atTop, ∃ h : b ∈ A.U 0, A.placedSection n 0 ⟨b, h⟩ = (e n : Y n))
    (s : (n : ℕ) → ℂ → Y n) {r : ℝ} (hr : 0 < r) (hrA : r ≤ A.radius 0)
    (hs : ∀ᶠ n in atTop,
      let D := ball (chartAt ℂ b b) r
      s n (chartAt ℂ b b) = (e n : Y n) ∧ ContinuousOn (s n) D ∧
      EqOn (p n ∘ s n) (E.chart n b) D) :
    ∀ᶠ n in atTop, EqOn (A.chart n 0) (s n) (ball (chartAt ℂ b b) r) := by
  let G := subgroupQuotientProj b H
  let w := chartAt ℂ b b
  let D := ball w r
  have hg : G (A.a 0) = b := (congrArg G ha).trans (SubgroupQuotient.basepointFiber b H).2
  have hAChart := A.placed_chart 0
  change (∀ᶠ n in atTop, ∃ h : MapsTo (E.coordinate n (G (A.a 0)))
      (ball (chartAt ℂ (G (A.a 0)) (G (A.a 0))) (A.radius 0)) (A.U 0),
    (∀ z (hz : z ∈ ball (chartAt ℂ (G (A.a 0)) (G (A.a 0))) (A.radius 0)),
      A.chart n 0 z = A.placedSection n 0 ⟨E.coordinate n (G (A.a 0)) z, h hz⟩ ∧
      p n (A.chart n 0 z) = E.chart n (G (A.a 0)) z ∧
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (A.chart n 0) z) ∧
    InjOn (A.chart n 0) (ball (chartAt ℂ (G (A.a 0)) (G (A.a 0))) (A.radius 0))) at hAChart
  rw [hg] at hAChart
  have hSub : D ⊆ ball w (A.radius 0) := ball_subset_ball hrA
  have hw : w ∈ D := mem_ball_self hr
  let : PathConnectedSpace D :=
    isPathConnected_iff_pathConnectedSpace.mp ((convex_ball w r).isPathConnected ⟨w, hw⟩)
  filter_upwards [hAChart, E.coordinate_centre b, hA, hs] with n hChart hc hBase hSheet
  obtain ⟨h, hC, -⟩ := hChart
  obtain ⟨hb, he⟩ := hBase
  obtain ⟨hs₀, hsC, hpS⟩ := hSheet
  let C : D → Y n := fun z => A.chart n 0 z
  let S : D → Y n := fun z => s n z
  have hCc : Continuous C := continuousOn_iff_continuous_domRestrict.1
    (fun z hz => ((hC z (hSub hz)).2.2.continuousAt.continuousWithinAt))
  have hSc : Continuous S := continuousOn_iff_continuous_domRestrict.1 hsC
  have hEq : p n ∘ C = p n ∘ S := funext fun z => ((hC z (hSub z.2)).2.1).trans (hpS z.2).symm
  let wD : D := ⟨w, hw⟩
  have h₀ : C wD = S wD := by
    change A.chart n 0 w = s n w
    exact (hC w (hSub hw)).1.trans
      ((congrArg (A.placedSection n 0) (Subtype.ext hc)).trans (he.trans hs₀.symm))
  intro z hz
  exact congrFun ((hp n).eq_of_comp_eq hCc hSc hEq wD h₀) ⟨z, hz⟩

end Thurston
