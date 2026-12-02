module

public import Thurston.Cylinder.CylinderCorePower
public import Thurston.Topology.ModFinite

@[expose] public section

/-! # A punctured disc in the regular domain cannot carry an essential nonperipheral simple class -/

open Set Metric Topology LiZhongQC
open scoped Manifold ENNReal

noncomputable section

namespace Thurston

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ChartedSpace ℂ Y]
  {A : Finset Y}

/-- Any simple essential nonperipheral loop contained in an embedded conformal
punctured disc would have arbitrarily large curve modulus. -/
theorem not_essential_or_peripheral_of_homotopic_into_punctured_disc
    {π : ℂ → Y} (hπ : MS.IsHoloDiscCover (A : Set Y) π)
    {e : ℂ → puncturedOpens A} {R : ℝ} (hR : 0 < R)
    (hei : InjOn e (ball (0 : ℂ) R \ {0}))
    (heh : ∀ z ∈ ball (0 : ℂ) R \ {0}, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e z)
    (α γ : C(Circle, puncturedOpens A)) (hαi : Function.Injective α)
    (hclass : γ.Homotopic α)
    (hγ : range γ ⊆ e '' (ball (0 : ℂ) R \ {0})) :
    ¬ IsEssentialLoop α ∨ IsPeripheralLoop A α := by
  by_contra! h
  let P : Set ℂ := ball (0 : ℂ) R \ {0}
  have hPo : IsOpen P := isOpen_ball.sdiff isClosed_singleton
  have hec : ContinuousOn e P := fun z hz => (heh z hz).continuousAt.continuousWithinAt
  let g := Function.invFunOn e P
  have hmem (t : Circle) : g (γ t) ∈ P := Function.invFunOn_mem (hγ (mem_range_self t))
  have hproj (t : Circle) : e (g (γ t)) = γ t := Function.invFunOn_eq (hγ (mem_range_self t))
  have hgc : Continuous (fun t => g (γ t)) :=
    (continuousOn_invFunOn_of_injOn hPo hec hei).comp_continuous γ.continuous
      (fun t => hγ (mem_range_self t))
  let K := range (fun t => ‖g (γ t)‖)
  have hK : IsCompact K := isCompact_range hgc.norm
  have hKne : K.Nonempty := range_nonempty _
  obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn hKne continuous_id.continuousOn
  obtain ⟨t₀, ht₀⟩ := hp
  have hp0 : 0 < p := ht₀ ▸ norm_pos_iff.2 (hmem t₀).2
  have hpR : p < R := ht₀ ▸ mem_ball_zero_iff.1 (hmem t₀).1
  have hfinite : curveMod α < ⊤ := curveMod_lt_top_puncturedOpens hπ α h.1 h.2
  let M : ℝ := (curveMod α).toReal + 1
  let a := min (p / 2) (R / Real.exp (2 * Real.pi * M))
  have ha0 : 0 < a := lt_min (by positivity) (by positivity)
  have hap : a < p := (min_le_left _ _).trans_lt (by linarith)
  have haR : a < R := hap.trans hpR
  have hsub : annulus a R ⊆ P := fun z hz => ⟨mem_ball_zero_iff.2 hz.2,
    norm_pos_iff.1 (ha0.trans hz.1)⟩
  let E : ConfAnnulus (puncturedOpens A) :=
    ⟨a, R, ha0, haR, e, hei.mono hsub, fun z hz => heh z (hsub hz)⟩
  have hE (t : Circle) : γ t ∈ E.image :=
    ⟨g (γ t), ⟨hap.trans_le (hmin (mem_range_self t)), mem_ball_zero_iff.1 (hmem t).1⟩, hproj t⟩
  have hb := E.mod_le_curveMod (E.hasCore_of_loop_inside hπ α γ hαi h.1 h.2 hE hclass)
  have hlog : 2 * Real.pi * M ≤ Real.log (R / a) := by
    rw [← Real.log_exp (2 * Real.pi * M)]
    apply Real.log_le_log (Real.exp_pos _)
    apply (le_div_iff₀ ha0).2
    rw [mul_comm]
    exact (le_div_iff₀ (Real.exp_pos _)).1 (min_le_right _ _)
  have hbound : M ≤ Real.log (R / a) / (2 * Real.pi) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * Real.pi)).2
    linarith only [hlog, mul_comm M (2 * Real.pi)]
  have hineq := (ENNReal.ofReal_le_ofReal hbound).trans (E.mod_eq ▸ hb)
  rw [← ENNReal.ofReal_toReal hfinite.ne] at hineq
  exact (not_le_of_gt (by dsimp [M]; linarith : (curveMod α).toReal < M))
    ((ENNReal.ofReal_le_ofReal_iff (ENNReal.toReal_nonneg)).1 hineq)

end Thurston
