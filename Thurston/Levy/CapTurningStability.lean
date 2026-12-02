module

public import Thurston.Levy.CapTurning
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Topology.Order.Compact

@[expose] public section

/-! # Preserving the winding class under convergence on a cap circle -/

open Set Filter Topology Complex
open scoped unitInterval

noncomputable section

namespace Thurston

/-- Pointwise perturbations smaller than the original norm preserve the
homotopy class of a map into the nonzero complex plane. -/
theorem homotopic_nonzero_of_norm_sub_lt {Z : Type*} [TopologicalSpace Z]
    {f g : C(Z, {z : ℂ // z ≠ 0})}
    (h : ∀ z, ‖(g z : ℂ) - (f z : ℂ)‖ < ‖(f z : ℂ)‖) :
    f.Homotopic g := by
  let F (u : I × Z) := (f u.2 : ℂ) + ((u.1 : ℝ) : ℂ) * ((g u.2 : ℂ) - (f u.2 : ℂ))
  have hF (u : I × Z) : F u ≠ 0 := by
    intro e
    have he : (f u.2 : ℂ) = -(((u.1 : ℝ) : ℂ) * ((g u.2 : ℂ) - (f u.2 : ℂ))) := by
      apply eq_neg_of_add_eq_zero_left
      exact e
    have he' : ‖(f u.2 : ℂ)‖ =
        ‖((u.1 : ℝ) : ℂ)‖ * ‖(g u.2 : ℂ) - (f u.2 : ℂ)‖ := by
      calc ‖(f u.2 : ℂ)‖ = ‖-(((u.1 : ℝ) : ℂ) * ((g u.2 : ℂ) - (f u.2 : ℂ)))‖ :=
            congrArg norm he
        _ = _ := by rw [norm_neg, norm_mul]
    have ht : ‖((u.1 : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg u.1.2.1]
      exact u.1.2.2
    exact (not_lt_of_ge (he'.trans_le (by simpa only [one_mul] using mul_le_mul_of_nonneg_right ht (norm_nonneg (↑(g u.2) - (↑(f u.2) : ℂ)))))) (h u.2)
  have hFc : Continuous F := by
    dsimp [F]
    fun_prop
  let H : C(I × Z, {z : ℂ // z ≠ 0}) := ⟨_, hFc.subtype_mk hF⟩
  refine ⟨⟨H, fun z => ?_, fun z => ?_⟩⟩
  · apply Subtype.ext
    simp [H, F]
  · apply Subtype.ext
    simp [H, F]

/-- Uniform convergence to a nonzero tangent-evaluation loop preserves its
winding class for all sufficiently late approximations. -/
theorem eventually_homotopic_of_tendstoUniformly_nonzero
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [Nonempty Z]
    (f : C(Z, {z : ℂ // z ≠ 0})) (g : ℕ → C(Z, ℂ))
    (h : TendstoUniformly (fun n => g n) (fun z => (f z : ℂ)) atTop) :
    ∀ᶠ n in atTop, ∃ g' : C(Z, {z : ℂ // z ≠ 0}), f.Homotopic g' ∧
      ∀ z, (g' z : ℂ) = g n z := by
  classical
  have hc : Continuous (fun z => ‖(f z : ℂ)‖) := (continuous_subtype_val.comp f.continuous).norm
  obtain ⟨z₀, -, hz₀⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty : (univ : Set Z).Nonempty)
    hc.continuousOn
  let a := ‖(f z₀ : ℂ)‖
  have ha : 0 < a := norm_pos_iff.2 (f z₀).2
  filter_upwards [Metric.tendstoUniformly_iff.1 h a ha] with n hn
  have hclose (z : Z) : ‖g n z - (f z : ℂ)‖ < ‖(f z : ℂ)‖ := by
    have hn' := hn z
    rw [dist_comm, dist_eq_norm] at hn'
    exact hn'.trans_le (hz₀ (Set.mem_univ z))
  have hgn (z : Z) : g n z ≠ 0 := by
    intro he
    have hn' := hclose z
    simpa only [he, zero_sub, norm_neg, lt_self_iff_false] using hn'
  let g' : C(Z, {z : ℂ // z ≠ 0}) := ⟨_, (g n).continuous.subtype_mk hgn⟩
  exact ⟨g', homotopic_nonzero_of_norm_sub_lt hclose, fun _ => rfl⟩

end Thurston
