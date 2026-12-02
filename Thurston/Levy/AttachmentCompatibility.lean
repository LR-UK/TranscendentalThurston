module

public import Thurston.Levy.CollapsingChartPlacement

@[expose] public section

/-! # Attachment points of compatible collapsing transitions -/

open Set Filter Topology

namespace Thurston

/-- If two attachment points on the middle chart are distinct, the outer
charts see the middle chart and the opposite outer chart at the same point. -/
theorem attachment_eq_of_distinct_middle_attachments
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [T2Space Z]
    (f : ℕ → X → Y) (g : ℕ → Y → Z) (h : ℕ → X → Z)
    (hcomp : ∀ n x, g n (f n x) = h n x)
    {a : X} {b c : Y} {d : Z} {a' : X} {d' : Z}
    (hf : ∀ x : X, x ≠ a → Tendsto (fun n => f n x) atTop (𝓝 b))
    (hg : ∀ (y : ℕ → Y) {y₀ : Y}, Tendsto y atTop (𝓝 y₀) → y₀ ≠ c →
      Tendsto (fun n => g n (y n)) atTop (𝓝 d))
    (hh : ∀ x : X, x ≠ a' → Tendsto (fun n => h n x) atTop (𝓝 d'))
    (hbc : b ≠ c) (hx : ∃ x : X, x ≠ a ∧ x ≠ a') :
    d' = d := by
  obtain ⟨x, hxa, hxa'⟩ := hx
  have hlim : Tendsto (fun n => h n x) atTop (𝓝 d) := by
    simpa only [hcomp] using hg (fun n => f n x) (hf x hxa) hbc
  exact tendsto_nhds_unique (hh x hxa') hlim

/-- Pairwise eventual separation of finitely many placed compact cores
holds simultaneously. -/
theorem eventually_pairwise_disjoint_chart_cores
    {J X : Type*} [Finite J]
    (place : ℕ → J → Set X)
    (h : ∀ i j, i ≠ j → ∀ᶠ n in atTop, Disjoint (place n i) (place n j)) :
    ∀ᶠ n in atTop, Pairwise fun i j => Disjoint (place n i) (place n j) := by
  classical
  have he : ∀ i j, ∀ᶠ n in atTop, i ≠ j → Disjoint (place n i) (place n j) := by
    intro i j
    by_cases hne : i = j
    · exact Eventually.of_forall fun _ hn => (hn hne).elim
    · exact (h i j hne).mono fun _ hd _ => hd
  simpa only [Pairwise, eventually_all] using
    (show ∀ i j, ∀ᶠ n in atTop, i ≠ j → Disjoint (place n i) (place n j) from he)

end Thurston
