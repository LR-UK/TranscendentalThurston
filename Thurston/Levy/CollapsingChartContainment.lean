module

public import Thurston.Levy.CollapsingChartPlacement

@[expose] public section

/-! # Uniform containment of compact sets across a collapsing transition -/

open Set Filter Topology Function

namespace Thurston

/-- A collapsing transition sends a compact subset avoiding its
exceptional point into any neighbourhood of the attachment point
eventually. -/
theorem eventually_mapsTo_compact_of_collapse_off_exceptional
    {X Y : Type*} [TopologicalSpace X] [FirstCountableTopology X] [TopologicalSpace Y]
    (g : ℕ → X → Y) {a : X} {b : Y}
    (h : ∀ (σ : ℕ → ℕ), StrictMono σ → ∀ (x : ℕ → X) {x₀ : X},
      Tendsto x atTop (𝓝 x₀) → x₀ ≠ a → Tendsto (fun n => g (σ n) (x n)) atTop (𝓝 b))
    {K : Set X} (hK : IsCompact K) (ha : a ∉ K) {U : Set Y} (hU : U ∈ 𝓝 b) :
    ∀ᶠ n in atTop, MapsTo (g n) K U := by
  by_contra hn
  obtain ⟨σ, hσ, hbad⟩ := extraction_of_frequently_atTop (Filter.not_eventually.1 hn)
  have hbad' (n : ℕ) : ∃ x ∈ K, g (σ n) x ∉ U := by
    by_contra! hc
    exact hbad n hc
  choose x hx hU' using hbad'
  obtain ⟨x₀, hx₀, τ, hτ, hconv⟩ := hK.tendsto_subseq hx
  have hne : x₀ ≠ a := fun e => ha (e ▸ hx₀)
  have he := (h (σ ∘ τ) (hσ.comp hτ) (x ∘ τ) hconv hne).eventually hU
  obtain ⟨n, hn⟩ := he.exists
  exact hU' (τ n) hn


/-- Uniform containment on compact subsets also controls moving points
whose limit avoids the exceptional point. -/
theorem tendsto_of_eventually_mapsTo_compact_off_exceptional
    {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace Y]
    (g : ℕ → X → Y) {a : X} {b : Y}
    (h : ∀ (K U : Set _), IsCompact K → a ∉ K → U ∈ 𝓝 b →
      ∀ᶠ n in atTop, MapsTo (g n) K U)
    {x : ℕ → X} {x₀ : X} (hx : Tendsto x atTop (𝓝 x₀)) (hx₀ : x₀ ≠ a) :
    Tendsto (fun n => g n (x n)) atTop (𝓝 b) := by
  obtain ⟨U, V, hU, hV, ha, hxV, hUV⟩ := t2_separation hx₀.symm
  have hK : IsCompact Uᶜ := hU.isClosed_compl.isCompact
  have hAvoid : a ∉ Uᶜ := by simpa only [mem_compl_iff, not_not] using ha
  have hIn : ∀ᶠ n in atTop, x n ∈ Uᶜ :=
    hx.eventually (Filter.mem_of_superset (hV.mem_nhds hxV)
      (fun _ hV' hU' => disjoint_left.1 hUV hU' hV'))
  apply tendsto_def.2
  intro W hW
  filter_upwards [h Uᶜ W hK hAvoid hW, hIn] with n hn hxN
  exact hn hxN

end Thurston
