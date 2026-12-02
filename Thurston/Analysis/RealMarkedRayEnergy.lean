module

public import Thurston.Analysis.RayEnergy

@[expose] public section

/-! # Relating rescaled differential area to the real ray energy -/

open Filter Topology LiZhongQC
open scoped ENNReal NNReal Manifold ContDiff
noncomputable section

namespace Thurston

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S}

/-- Calibration by the same marked measured foliation makes the
actual real energies converge to a finite positive limit. -/
theorem exists_pos_real_markedRayEnergy_limit
    (m : ℝ → MarkedStructure S) (G : SimpleClass A → ℝ≥0∞)
    (r : ∀ t : ℝ, puncturedOpens ((m t).markImage A) → ℂ → ℂ)
    (hDist : ∀ s t : ℝ, 0 ≤ s → s ≤ t → MarkedStructure.teichDist (A : Set S) (m s) (m t) ≤ t - s)
    {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hG : ∀ t ≥ 0, normSq (m t) G ≤ C * ENNReal.ofReal (Real.exp (-(2 * t))))
    (h₀ : 0 < normSq (m 0) G) (hr : ∀ t ≥ 0, quadDiffNorm (r t) = normSq (m t) G) :
    let e (t : ℝ) := Real.exp (2 * t) * (quadDiffNorm (r t)).toReal
    ∃ E : ℝ, 0 < E ∧ Tendsto e atTop (𝓝 E) ∧ (∀ t ≥ 0, e t ≤ E) := by
  intro e
  let M (t : ℝ≥0) := m (t : ℝ)
  have hm := monotone_rayEnergy M G (fun s t hs => hDist s t s.2 hs)
  have hBound t := rayEnergy_le_of_ray_bound M G (fun u => hG u u.2) t
  obtain ⟨E, hE, -, hEt, hLim⟩ := exists_pos_finite_rayEnergy_limit M G hm hC hBound h₀
  have hT : Tendsto Real.toNNReal atTop atTop := by
    refine tendsto_atTop_atTop.2 fun a => ⟨(a : ℝ), fun x hx => ?_⟩
    exact_mod_cast hx.trans (Real.le_coe_toNNReal x)
  have hCompare (t : ℝ) (ht : 0 ≤ t) : (rayEnergy M G t.toNNReal).toReal = e t := by
    simp only [rayEnergy, M, Real.coe_toNNReal t ht, e, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.exp_nonneg _), hr t ht]
  have hEub (t : ℝ≥0) : rayEnergy M G t ≤ E :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hLim
      (Eventually.mono (eventually_ge_atTop t) fun _ hu => hm hu)
  have hConv : Tendsto (fun t : ℝ => (rayEnergy M G t.toNNReal).toReal) atTop (𝓝 E.toReal) :=
    (ENNReal.tendsto_toReal hEt).comp (hLim.comp hT)
  have hEv : (fun t : ℝ => (rayEnergy M G t.toNNReal).toReal) =ᶠ[atTop] e := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact hCompare t ht
  refine ⟨E.toReal, ENNReal.toReal_pos hE.ne' hEt, hConv.congr' hEv, fun t ht => ?_⟩
  rw [← hCompare t ht]
  exact ENNReal.toReal_mono hEt (hEub _)

end Thurston
