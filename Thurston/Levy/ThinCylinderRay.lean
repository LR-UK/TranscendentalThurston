module

public import Thurston.Levy.ThinCylinder

@[expose] public section

/-! # The concentration limit and the final thin-cylinder contradiction -/

open Set Filter Topology MeasureTheory

noncomputable section

namespace Thurston

/-- A limit along real time follows if every diverging sequence has a
subsequence reaching that limit. This is the passage from stable
subsequences to the concentration assertion for the whole ray. -/
theorem tendsto_atTop_of_convergent_subsequence_of_every_sequence
    {X : Type*} [TopologicalSpace X] {f : ℝ → X} {x : X}
    (h : ∀ t : ℕ → ℝ, Tendsto t atTop atTop →
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (fun n => f (t (σ n))) atTop (𝓝 x)) :
    Tendsto f atTop (𝓝 x) := by
  classical
  refine tendsto_def.2 fun U hU => ?_
  by_contra hnot
  have hfail : ∀ s : ℝ, ∃ t : ℝ, s ≤ t ∧ f t ∉ U := by
    change ¬ (∀ᶠ t in atTop, f t ∈ U) at hnot
    rw [eventually_atTop] at hnot
    push_neg at hnot
    exact hnot
  choose t htime hbad using fun n : ℕ => hfail n
  have ht : Tendsto t atTop atTop := tendsto_atTop_mono htime tendsto_natCast_atTop_atTop
  obtain ⟨σ, -, hσ⟩ := h t ht
  obtain ⟨n, hn⟩ := (hσ.eventually hU).exists
  exact hbad (σ n) hn

/-- Once the mass outside long cylinders tends to zero, freeze one late
reference measure and apply the tilted-cylinder contradiction. -/
theorem thin_cylinder_contradiction_of_mass_concentration {X : Type*} [MeasurableSpace X]
    (lam : ℝ → Measure X) [∀ t, IsFiniteMeasure (lam t)]
    {E K₀ : ℝ} {r : ℕ} (hE : 0 < E) (hr : 0 < r) (hK : 0 < K₀)
    (cyl : ℝ → Finset (Set X))
    (hcard : ∀ t, (cyl t).card ≤ r)
    (hmeas : ∀ t, ∀ C ∈ cyl t, MeasurableSet C)
    (hmass : Tendsto (fun t => (lam t).real univ) atTop (𝓝 E))
    (hsmall : Tendsto (fun t => (lam t).real (⋃ C ∈ cyl t, C)ᶜ) atTop (𝓝 0))
    (hTV : ∀ ε : ℝ, 0 < ε → ∃ s₀ : ℝ, ∀ s ≥ s₀, ∀ t ≥ s₀, ∀ B : Set X,
      MeasurableSet B → (lam s).real B ≤ (lam t).real B + ε)
    (hflat : ∀ t, ∀ C ∈ cyl t, ∃ A a b : ℝ, 0 < A ∧ a ≠ 0 ∧ K₀ < tiltedMod A a b t ∧
      ∀ u, t < u → tiltedMod A a b u = K₀ → Disjoint C (⋃ C' ∈ cyl u, C')) :
    False := by
  let ε := E / (8 * (r + 1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨s₀, hTV₀⟩ := hTV ε hε
  have hmass' := hmass.eventually (lt_mem_nhds (show 3 * E / 4 < E by linarith))
  obtain ⟨s, hsMass, hs⟩ := (hmass'.and (eventually_ge_atTop s₀)).exists
  obtain ⟨u₀, hu₀⟩ := eventually_atTop.1 (hsmall.eventually (gt_mem_nhds hε))
  let t₀ := max s u₀
  refine thin_cylinder_contradiction (lam s) hE hr hK (t₀ := t₀) hsMass cyl hcard hmeas ?_ (hflat t₀)
  intro t ht
  have ht₀ : s₀ ≤ t := hs.trans ((le_max_left s u₀).trans ht)
  have hu : u₀ ≤ t := (le_max_right s u₀).trans ht
  have hcomp : MeasurableSet ((⋃ C ∈ cyl t, C)ᶜ) := (Finset.measurableSet_biUnion _ (hmeas t)).compl
  have he := hTV₀ s hs t ht₀ _ hcomp
  have h₁ : (lam t).real (⋃ C ∈ cyl t, C)ᶜ < ε := hu₀ t hu
  change (lam s).real (⋃ C ∈ cyl t, C)ᶜ < 2 * ε
  linarith

end Thurston
