module

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Topology.DenseEmbedding
public import Mathlib.Topology.Path

@[expose] public section

/-! # Joining the two ends of a parametrised line -/

open Set Function Filter Topology unitInterval

namespace Thurston

/-- A continuous parametrised line with limits at both ends gives a
path whose interior stays in the image of the line. -/
theorem exists_path_of_tendsto_both_ends
    {X : Type*} [TopologicalSpace X] [T3Space X]
    (f : C(ℝ, X)) {a b : X} (hbot : Tendsto f atBot (𝓝 a)) (htop : Tendsto f atTop (𝓝 b)) :
    ∃ p : Path a b, ∀ t : I, t ≠ 0 → t ≠ 1 → p t ∈ range f := by
  let sig := unitInterval.sigmoid
  have hEmb : IsEmbedding sig := Topology.isEmbedding_sigmoid
  have hDense : DenseRange sig := by
    change Dense (range sig)
    have h01 : (0 : I) ≠ 1 := fun h => zero_ne_one (congrArg (fun t : I => (t : ℝ)) h)
    rw [show range sig = Ioo (0 : I) 1 from unitInterval.range_sigmoid, dense_iff_closure_eq,
      closure_Ioo h01]
    exact eq_univ_of_forall fun t => ⟨t.2.1, t.2.2⟩
  let d : IsDenseInducing sig := ⟨hEmb.isInducing, hDense⟩
  have hbot' : Tendsto (id : ℝ → ℝ) (comap sig (𝓝 (0 : I))) atBot := by
    refine tendsto_atBot.2 fun r => ?_
    refine mem_comap.2 ⟨Iio (sig r), Iio_mem_nhds (unitInterval.sigmoid_pos r), ?_⟩
    intro s hs
    exact (OrderEmbedding.sigmoid.lt_iff_lt.1 hs).le
  have htop' : Tendsto (id : ℝ → ℝ) (comap sig (𝓝 (1 : I))) atTop := by
    refine tendsto_atTop.2 fun r => ?_
    refine mem_comap.2 ⟨Ioi (sig r), Ioi_mem_nhds (unitInterval.sigmoid_lt_one r), ?_⟩
    intro s hs
    exact (OrderEmbedding.sigmoid.lt_iff_lt.1 hs).le
  have h₀ : Tendsto f (comap sig (𝓝 (0 : I))) (𝓝 a) := hbot.comp hbot'
  have h₁ : Tendsto f (comap sig (𝓝 (1 : I))) (𝓝 b) := htop.comp htop'
  have hRange (t : I) (h₀ : t ≠ 0) (h₁ : t ≠ 1) : t ∈ range sig := by
    rw [show range sig = Ioo (0 : I) 1 from unitInterval.range_sigmoid]
    exact ⟨lt_of_le_of_ne t.2.1 h₀.symm, lt_of_le_of_ne t.2.2 h₁⟩
  have hCont : Continuous (d.extend f) := by
    apply d.continuous_extend
    intro t
    by_cases ht₀ : t = 0
    · subst t
      exact ⟨a, h₀⟩
    by_cases ht₁ : t = 1
    · subst t
      exact ⟨b, h₁⟩
    obtain ⟨r, rfl⟩ := hRange t ht₀ ht₁
    exact ⟨f r, (hEmb.isInducing.nhds_eq_comap r) ▸ f.continuous.continuousAt⟩
  let P : Path a b :=
    ⟨⟨d.extend f, hCont⟩, d.extend_eq_of_tendsto h₀, d.extend_eq_of_tendsto h₁⟩
  refine ⟨P, fun t ht₀ ht₁ => ?_⟩
  obtain ⟨r, rfl⟩ := hRange t ht₀ ht₁
  exact ⟨r, (d.extend_eq f.continuous r).symm⟩

end Thurston
