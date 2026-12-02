module

public import Mathlib.Topology.Sequences
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

/-! # Disjoint eventual chart placements from a collapsing transition -/

open Set Filter Topology Function

namespace Thurston

/-- If a transition collapses away from its exceptional point, two
compact sets avoiding the respective attachment points are eventually
disjoint after applying the transition. -/
theorem eventually_disjoint_image_of_collapse_off_exceptional
    {X Y : Type*} [TopologicalSpace X] [FirstCountableTopology X] [TopologicalSpace Y] [T2Space Y]
    (g : ℕ → X → Y) {a : X} {b : Y}
    (h : ∀ (σ : ℕ → ℕ), StrictMono σ → ∀ (x : ℕ → X) {x₀ : X},
      Tendsto x atTop (𝓝 x₀) → x₀ ≠ a → Tendsto (fun n => g (σ n) (x n)) atTop (𝓝 b))
    {K : Set X} {L : Set Y} (hK : IsCompact K) (hL : IsCompact L)
    (ha : a ∉ K) (hb : b ∉ L) :
    ∀ᶠ n in atTop, Disjoint (g n '' K) L := by
  by_contra hbad
  have hf : ∃ᶠ n in atTop, ¬ Disjoint (g n '' K) L := Filter.not_eventually.1 hbad
  obtain ⟨σ, hσ, hj⟩ := extraction_of_frequently_atTop hf
  have he (n : ℕ) : ∃ x ∈ K, g (σ n) x ∈ L := by
    by_contra! hn
    apply hj n
    apply Set.disjoint_left.2
    rintro _ ⟨x, hx, rfl⟩ hL
    exact hn x hx hL
  choose x hx hxL using he
  obtain ⟨x₀, hx₀, τ, hτ, hconv⟩ := hK.tendsto_subseq hx
  have h₀ : x₀ ≠ a := fun e => ha (e ▸ hx₀)
  have hlim := h (σ ∘ τ) (hσ.comp hτ) (x ∘ τ) hconv h₀
  exact hb (hL.isClosed.mem_of_tendsto hlim (Eventually.of_forall fun n => hxL (τ n)))

end Thurston
