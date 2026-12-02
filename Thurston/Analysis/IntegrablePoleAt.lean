module

public import Thurston.Analysis.IntegrableSimplePole

@[expose] public section

/-! # Removable or simple poles at arbitrary chart centres -/

open Set Filter Metric Topology Function MeasureTheory
open scoped ENNReal

namespace Thurston

/-- A finite-area holomorphic quadratic coefficient has at most a
simple pole at an arbitrary puncture in a planar chart. -/
theorem exists_simple_pole_of_integrable_coefficient_at
    {f : ℂ → ℂ} {p : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball p R \ {p}))
    (hfin : (∫⁻ z in ball p R \ {p}, ENNReal.ofReal ‖f z‖) < ⊤) :
    ∃ (a : ℂ) (g : ℂ → ℂ), DifferentiableOn ℂ g (ball p R) ∧
      ∀ z ∈ ball p R \ {p}, f z = a / (z - p) + g z := by
  let T (z : ℂ) := z + p
  have hpre : T ⁻¹' (ball p R \ {p}) = ball 0 R \ {0} := by
    ext z
    simp [T, mem_ball, dist_eq_norm]
  have hTd : Differentiable ℂ T := differentiable_id.add_const p
  have hdiff : DifferentiableOn ℂ (f ∘ T) (ball 0 R \ {0}) := by
    rw [← hpre]
    exact hf.comp hTd.differentiableOn (mapsTo_preimage _ _)
  have harea : (∫⁻ z in ball (0 : ℂ) R \ {0}, ENNReal.ofReal ‖(f ∘ T) z‖) < ⊤ := by
    rw [← hpre]
    have h := (measurePreserving_add_right volume p).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.addRight p).measurableEmbedding (fun z => ENNReal.ofReal ‖f z‖)
      (ball p R \ {p})
    change (∫⁻ z in T ⁻¹' (ball p R \ {p}), ENNReal.ofReal ‖(f ∘ T) z‖) =
      (∫⁻ z in ball p R \ {p}, ENNReal.ofReal ‖f z‖) at h
    rwa [h]
  obtain ⟨a, g, hg, h⟩ := exists_simple_pole_of_integrable_coefficient hR hdiff harea
  let S (z : ℂ) := z - p
  have hball (z : ℂ) (hz : z ∈ ball p R) : S z ∈ ball 0 R := by
    simpa only [S, mem_ball_zero_iff, mem_ball, dist_eq_norm, sub_zero] using hz
  refine ⟨a, g ∘ S, hg.comp ((differentiable_id.sub_const p).differentiableOn) hball,
    fun z hz => ?_⟩
  have hz' : S z ∈ ball (0 : ℂ) R \ {0} :=
    ⟨hball z hz.1, sub_ne_zero.2 hz.2⟩
  have he := h (S z) hz'
  change f (z - p + p) = a / (z - p) + g (z - p) at he
  rw [sub_add_cancel] at he
  exact he

end Thurston
