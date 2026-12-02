module

public import Thurston.Levy.CapFirstExit
public import Thurston.Levy.CapCrossingLength

@[expose] public section

/-! # A path leaving a regular cap collar has a positive length cost -/

open Set Topology LiZhongQC
open scoped Manifold ContDiff ENNReal NNReal

namespace Thurston

/-- A path passing through the middle circle of a regular annular band
and leaving the band traverses at least the smaller of its two radial
gaps. The estimate uses the entire path length. -/
theorem ofReal_min_radial_gap_le_phiLengthPath_of_exit_in_chart
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    {q : X → ℂ → ℂ} {a b : X} (γ : Path a b)
    (e : OpenPartialHomeomorph X ℂ) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X) (p : ℂ → ℂ)
    (hcov : ∀ y z, z ∈ e.target → e.symm z ∈ (chartAt ℂ y).source →
      p z = q y (chartAt ℂ y (e.symm z)) * deriv (chartAt ℂ y ∘ e.symm) z ^ 2) {s t r mid R δ : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1)
    {V : Set X} (hV : IsOpen V) (hsV : γ.extend s ∈ V) (htV : γ.extend t ∉ V)
    (hVchart : closure V ⊆ e.source)
    (hδ : 0 ≤ δ) (hρ : ∀ y ∈ closure V, δ ≤ Real.sqrt ‖p (e y)‖)
    (hmid : ‖e (γ.extend s)‖ = mid) (hrm : r ≤ mid) (hmR : mid ≤ R)
    (hfront : ∀ y ∈ frontier V, ‖e y‖ = r ∨ ‖e y‖ = R)
    (hK : ∀ u ∈ Icc s t, (∀ v ∈ Icc s u, γ.extend v ∈ closure V) →
      ∃ K : ℝ≥0, LipschitzOnWith K (fun v => e (γ.extend v)) (Icc s u)) :
    ENNReal.ofReal (δ * min (mid - r) (R - mid)) ≤ phiLengthPath q γ := by
  obtain ⟨u, hsu, hut, huV, hbefore⟩ :=
    exists_first_exit_frontier γ.continuous_extend hV hst hsV htV
  have hseg : ∀ v ∈ Icc s u, γ.extend v ∈ closure V := by
    intro v hv
    rcases hv.2.lt_or_eq with hvu | rfl
    · exact subset_closure (hbefore ⟨hv.1, hvu⟩)
    · exact frontier_subset_closure huV
  obtain ⟨K, hKu⟩ := hK u ⟨hsu.le, hut⟩ hseg
  have hgap := ofReal_abs_radial_gap_le_phiLengthPath_in_chart γ e he p hcov hs hsu.le (hut.trans ht) hδ
    (fun v hv => hVchart (hseg v hv)) (fun v hv => hρ _ (hseg v hv)) hmid rfl hKu
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hδ)).trans hgap
  rcases hfront _ huV with hlow | hhigh
  · rw [hlow, abs_of_nonpos (sub_nonpos.2 hrm)]
    linarith [min_le_left (mid - r) (R - mid)]
  · rw [hhigh, abs_of_nonneg (sub_nonneg.2 hmR)]
    exact min_le_right _ _

/-- A path passing through the middle circle of a regular annular band
and leaving the band traverses at least the smaller of its two radial
gaps. The estimate uses the entire path length. -/
theorem ofReal_min_radial_gap_le_phiLengthPath_of_exit
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q) {a b : X} (γ : Path a b)
    (x : X) {s t r mid R δ : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1)
    {V : Set X} (hV : IsOpen V) (hsV : γ.extend s ∈ V) (htV : γ.extend t ∉ V)
    (hVchart : closure V ⊆ (chartAt ℂ x).source)
    (hδ : 0 ≤ δ) (hρ : ∀ y ∈ closure V, δ ≤ Real.sqrt ‖q x (chartAt ℂ x y)‖)
    (hmid : ‖chartAt ℂ x (γ.extend s)‖ = mid) (hrm : r ≤ mid) (hmR : mid ≤ R)
    (hfront : ∀ y ∈ frontier V, ‖chartAt ℂ x y‖ = r ∨ ‖chartAt ℂ x y‖ = R)
    (hK : ∀ u ∈ Icc s t, (∀ v ∈ Icc s u, γ.extend v ∈ closure V) →
      ∃ K : ℝ≥0, LipschitzOnWith K (fun v => chartAt ℂ x (γ.extend v)) (Icc s u)) :
    ENNReal.ofReal (δ * min (mid - r) (R - mid)) ≤ phiLengthPath q γ :=
  ofReal_min_radial_gap_le_phiLengthPath_of_exit_in_chart γ (chartAt ℂ x)
    (IsManifold.chart_mem_maximalAtlas x) (q x)
    (fun y _ hz hy => s26u_law hq x y hz hy) hs hst ht hV hsV htV hVchart hδ hρ hmid hrm hmR hfront hK

end Thurston
