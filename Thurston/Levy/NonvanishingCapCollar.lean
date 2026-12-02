module

public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-! # A common punctured neighbourhood of regular cap coefficients -/

open Set Filter Metric Topology
noncomputable section
namespace Thurston

/-- Coefficients of finite meromorphic order are simultaneously
nonvanishing on a sufficiently small punctured disc. -/
theorem exists_common_punctured_disc_ne_zero
    {I : Type*} [Finite I] (a : I → ℂ → ℂ) (m : I → ℤ)
    (ha : ∀ i, MeromorphicAt (a i) 0)
    (hm : ∀ i, meromorphicOrderAt (a i) 0 = (m i : WithTop ℤ)) :
    ∃ ε ∈ Ioc (0 : ℝ) 1, ∀ i z, z ∈ ball (0 : ℂ) ε \ {0} → a i z ≠ 0 := by
  have h : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ i, a i z ≠ 0 := by
    apply Filter.eventually_all.2
    intro i
    exact (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (ha i)).1 (by rw [hm]; exact WithTop.coe_ne_top)
  obtain ⟨U, hU, hSub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨min r 1, ⟨lt_min hr one_pos, min_le_right _ _⟩, ?_⟩
  intro i z hz
  exact hSub ⟨hrU (ball_subset_ball (min_le_left _ _) hz.1), hz.2⟩ i

end Thurston
