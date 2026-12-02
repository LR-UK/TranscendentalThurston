module

public import Thurston.Cylinder.BgComparison
public import Thurston.Analysis.TrajectoryCost

@[expose] public section

/-! # The tangent vector of a trajectory (Q0002 step L5, speed identity)

For a Li–Zhong unit-speed horizontal trajectory `c` (`s26v_IsTrajAt q c t`: in the chart at `c t`,
the derivative `v` of `c` satisfies `q v² = 1`), Mathlib's tangent vector `mfderiv c t 1` is `v` in
the preferred-chart identification `T_{c t} Y = ℂ`.

* `mdifferentiableAt_traj`, `mfderiv_traj_apply_one`.

With `bg_comparison` and `|q| |v|² = 1`, this gives the coupled bound `F · G ≥ κ` of
`wVarOn_ge_of_lower` along trajectories.
-/

open Set Filter Topology LiZhongQC
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

universe u

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

attribute [local instance] realManifold

omit [IsManifold 𝓘(ℂ) ω Y] in
/-- A trajectory is differentiable as a curve in the real surface. -/
theorem mdifferentiableAt_traj {q : Y → ℂ → ℂ} {c : ℝ → Y} {t : ℝ} (hc : s26v_IsTrajAt q c t) :
    MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) c t := by
  obtain ⟨hcont, v, hv, -⟩ := hc
  rw [mdifferentiableAt_iff]
  refine ⟨hcont, ?_⟩
  have e : writtenInExtChartAt 𝓘(ℝ) 𝓘(ℝ, ℂ) t c = fun s => chartAt ℂ (c t) (c s) := by
    ext s; simp [writtenInExtChartAt]
  rw [e]
  simpa using hv.differentiableAt.differentiableWithinAt

omit [IsManifold 𝓘(ℂ) ω Y] in
/-- **The tangent vector of a trajectory is its chart velocity.** -/
theorem mfderiv_traj_apply_one {q : Y → ℂ → ℂ} {c : ℝ → Y} {t : ℝ} (hc : s26v_IsTrajAt q c t) :
    ∃ v : ℂ, q (c t) (chartAt ℂ (c t) (c t)) * v ^ 2 = 1 ∧
      @id ℂ (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) c t 1) = v := by
  have hmd := mdifferentiableAt_traj hc
  obtain ⟨hcont, v, hv, hqv⟩ := hc
  refine ⟨v, hqv, ?_⟩
  rw [hmd.mfderiv]
  have e : writtenInExtChartAt 𝓘(ℝ) 𝓘(ℝ, ℂ) t c = fun s => chartAt ℂ (c t) (c s) := by
    ext s; simp [writtenInExtChartAt]
  rw [e]
  simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ, extChartAt_self_apply, id_eq]
  rw [hv.hasFDerivAt.fderiv]
  change (1 : ℝ) • v = v
  exact one_smul ℝ v

end Thurston
