module

public import Thurston.Levy.CapWindingDegree
public import Thurston.Topology.FiniteAnnulusLift

@[expose] public section

/-! # Compatible small boundary circles across a finite family of caps -/

open Set Filter Metric Topology Complex
noncomputable section
namespace Thurston

/-- One small base radius works simultaneously for all caps whose
coordinates lie over the base by integer powers. The lifted radii
give the correct winding integers on every cap. -/
theorem exists_common_cap_radii_and_turnings
    {I : Type*} [Finite I] (q : I → ℂ → ℂ) (m : I → ℤ)
    (hq : ∀ i, MeromorphicAt (q i) 0)
    (hm : ∀ i, meromorphicOrderAt (q i) 0 = (m i : WithTop ℤ))
    (d : I → ℕ) (hd : ∀ i, 0 < d i)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r ∈ Ioo 0 ε, ∃ (ρ : I → ℝ) (α : I → C(Circle, {z : ℂ // z ≠ 0})),
      (∀ i, 0 < ρ i ∧ ρ i ^ d i = r ∧ nonzeroLoopDegree (α i) = m i + 2) ∧
      ∀ i (z : Circle), (α i z : ℂ) = q i (((ρ i : ℝ) : ℂ) * (z : ℂ)) *
        (Complex.I * (((ρ i : ℝ) : ℂ) * (z : ℂ))) ^ 2 := by
  classical
  choose R hR hW using fun i => exists_capTurning_degree_for_all_small_radii (hq i) (hm i)
  have hN : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, t ∈ ball (0 : ℝ) (R i ^ d i) :=
    Filter.eventually_all.2 fun i => ball_mem_nhds _ (pow_pos (hR i) (d i))
  obtain ⟨δ, hδ, hD⟩ := Metric.eventually_nhds_iff_ball.1 hN
  let r := min δ ε / 2
  have hmin : 0 < min δ ε := lt_min hδ hε
  have hr : 0 < r := half_pos hmin
  have hrδ : r < δ := (half_lt_self hmin).trans_le (min_le_left _ _)
  have hrε : r < ε := (half_lt_self hmin).trans_le (min_le_right _ _)
  have hRp (i : I) : r < R i ^ d i := by
    have h := hD r (mem_ball_zero_iff.2 (by simpa [Real.norm_of_nonneg hr.le] using hrδ)) i
    simpa only [mem_ball_zero_iff, Real.norm_of_nonneg hr.le] using h
  let ρ (i : I) := ConfAnnulus.rootRadius r (d i)
  have hρ (i : I) : 0 < ρ i := ConfAnnulus.rootRadius_pos r hr (d i)
  have hPow (i : I) : ρ i ^ d i = r := ConfAnnulus.rootRadius_pow r hr (hd i)
  have hρR (i : I) : ρ i < R i := by
    by_contra! hn
    exact (not_le_of_gt (hRp i)) ((pow_le_pow_left₀ (hR i).le hn (d i)).trans (hPow i).le)
  choose α hα hForms using fun i => hW i (ρ i) ⟨hρ i, hρR i⟩
  exact ⟨r, ⟨hr, hrε⟩, ρ, α, fun i => ⟨hρ i, hPow i, hα i⟩, hForms⟩

end Thurston