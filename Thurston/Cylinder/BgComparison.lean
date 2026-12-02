module

public import Thurston.Cylinder.RiemannianBackground

@[expose] public section

/-! # Comparing the Riemannian metric with `ds₀` (Stage 5.2, Q0003 step L2c)

Following Codex's answer to Q0003, `d₀` is the path metric of a smooth Riemannian metric `g`, and
`ds₀ = σ |dz|` stays the conformal element of the densities. This file proves the global two-sided
comparison `c · ds₀(v) ≤ ‖v‖_g ≤ C · ds₀(v)` on compact `Y`, starting with the chart computation.

* `norm_mfderiv_extChartAt_apply`: in the real structure of a Riemann surface, the derivative of the
  chart at `x`, taken at `y`, is multiplication by the derivative of the holomorphic chart transition:
  `|d(φ_x)_y v| = |τ'_{xy}(φ_y y)| |v|`.
-/

open Set Filter Topology LiZhongQC
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

universe u

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- **The chart derivative is multiplication by the transition derivative.** -/
theorem norm_mfderiv_extChartAt_apply {x y : Y} (hy : y ∈ (chartAt ℂ x).source) (v : ℂ) :
    letI : IsManifold 𝓘(ℝ, ℂ) ∞ Y := realManifold
    ‖@id ℂ (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) x) y v)‖ =
      ‖deriv (chartTransition x y) (chartAt ℂ y y)‖ * ‖v‖ := by
  let : IsManifold 𝓘(ℝ, ℂ) ∞ Y := realManifold
  have hext : (extChartAt 𝓘(ℝ, ℂ) x : Y → ℂ) = chartAt ℂ x := by
    ext p; simp
  have hyy : y ∈ (chartAt ℂ y).source := mem_chart_source ℂ y
  have hd := (s23_transition x y ((chartAt ℂ y).map_source hyy)
    (by rw [(chartAt ℂ y).left_inv hyy]; exact hy)).1
  rw [hext, mfderiv_chartAt_eq_tangentCoordChange hy, tangentCoordChange_def]
  have hfun : (extChartAt 𝓘(ℝ, ℂ) x ∘ (extChartAt 𝓘(ℝ, ℂ) y).symm) = chartTransition x y := by
    ext z; simp [chartTransition]
  have hpt : extChartAt 𝓘(ℝ, ℂ) y y = chartAt ℂ y y := by simp
  rw [hfun, hpt, modelWithCornersSelf_coe, range_id, fderivWithin_univ,
    hd.fderiv_restrictScalars ℝ]
  show ‖(fderiv ℂ (chartTransition x y) (chartAt ℂ y y)) v‖ = _
  have hv : (fderiv ℂ (chartTransition x y) (chartAt ℂ y y)) v =
      v * deriv (chartTransition x y) (chartAt ℂ y y) := by
    calc (fderiv ℂ (chartTransition x y) (chartAt ℂ y y)) v
        = (fderiv ℂ (chartTransition x y) (chartAt ℂ y y)) (v • (1 : ℂ)) := by rw [smul_eq_mul, mul_one]
      _ = v • (fderiv ℂ (chartTransition x y) (chartAt ℂ y y)) 1 := map_smul _ _ _
      _ = v * deriv (chartTransition x y) (chartAt ℂ y y) := by rw [smul_eq_mul]; rfl
  rw [hv, norm_mul, mul_comm]

/-- **`ds₀` is chart independent**: computed in the preferred chart at `y`, or in any chart at `x`
containing `y`, through the chart derivative. -/
theorem bg_ds0_chart {ψ : PartitionOfUnity Y Y} (hψ : ψ.IsSubordinate fun i => (chartAt ℂ i).source)
    {x y : Y} (hy : y ∈ (chartAt ℂ x).source) (v : ℂ) :
    letI : IsManifold 𝓘(ℝ, ℂ) ∞ Y := realManifold
    bgCoeff ψ y (chartAt ℂ y y) * ‖v‖ =
      bgCoeff ψ x (chartAt ℂ x y) * ‖@id ℂ (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) x) y v)‖ := by
  let : IsManifold 𝓘(ℝ, ℂ) ∞ Y := realManifold
  have hyy : y ∈ (chartAt ℂ y).source := mem_chart_source ℂ y
  have hz : chartAt ℂ y y ∈ (chartAt ℂ y).target := (chartAt ℂ y).map_source hyy
  have hzx : (chartAt ℂ y).symm (chartAt ℂ y y) ∈ (chartAt ℂ x).source := by
    rw [(chartAt ℂ y).left_inv hyy]; exact hy
  have hτ : chartTransition x y (chartAt ℂ y y) = chartAt ℂ x y := by
    show chartAt ℂ x ((chartAt ℂ y).symm (chartAt ℂ y y)) = _
    rw [(chartAt ℂ y).left_inv hyy]
  rw [norm_mfderiv_extChartAt_apply hy v, bgCoeff_law hψ y x hz hzx, hτ]
  ring

section Comparison

open Bundle

attribute [local instance] realManifold

variable [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ, ℂ) y)]
  [IsContinuousRiemannianBundle ℂ (fun y : Y => TangentSpace 𝓘(ℝ, ℂ) y)]

/-- **Local two-sided comparison of `g` with `ds₀`** near each point. -/
theorem bg_comparison_local {ψ : PartitionOfUnity Y Y}
    (hψ : ψ.IsSubordinate fun i => (chartAt ℂ i).source) (x : Y) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ y in 𝓝 x, ∀ v : TangentSpace 𝓘(ℝ, ℂ) y,
      c * (bgCoeff ψ y (chartAt ℂ y y) * ‖@id ℂ v‖) ≤ ‖v‖ ∧
        ‖v‖ ≤ C * (bgCoeff ψ y (chartAt ℂ y y) * ‖@id ℂ v‖) := by
  obtain ⟨C₁, hC₁, h₁⟩ := eventually_norm_mfderiv_extChartAt_lt 𝓘(ℝ, ℂ) x
  obtain ⟨C₂, hC₂, h₂⟩ := eventually_norm_symmL_trivializationAt_lt ℂ
    (fun y : Y => TangentSpace 𝓘(ℝ, ℂ) y) x
  set s₀ := bgCoeff ψ x (chartAt ℂ x x) with hs₀
  have hxx : x ∈ (chartAt ℂ x).source := mem_chart_source ℂ x
  have hs₀pos : 0 < s₀ := bgCoeff_pos hψ x ((chartAt ℂ x).map_source hxx)
  have hcont : ContinuousAt (fun y => bgCoeff ψ x (chartAt ℂ x y)) x :=
    ((bgCoeff_continuousOn hψ x).continuousAt
      ((chartAt ℂ x).open_target.mem_nhds ((chartAt ℂ x).map_source hxx))).comp
      ((chartAt ℂ x).continuousAt hxx)
  have hσ : ∀ᶠ y in 𝓝 x, s₀ / 2 < bgCoeff ψ x (chartAt ℂ x y) ∧
      bgCoeff ψ x (chartAt ℂ x y) < 2 * s₀ :=
    (hcont.eventually (Ioo_mem_nhds (by linarith) (by linarith)))
  refine ⟨(2 * s₀ * C₁)⁻¹, 2 * C₂ / s₀, by positivity, by positivity, ?_⟩
  filter_upwards [h₁, h₂, hσ, (chartAt ℂ x).open_source.mem_nhds hxx] with y hy1 hy2 hy3 hys v
  have hys' : y ∈ (extChartAt 𝓘(ℝ, ℂ) x).source := by simpa using hys
  set w := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) x) y v with hw
  have hb := bg_ds0_chart hψ hys (@id ℂ v)
  -- the chart image of `v` and its Euclidean norm
  have hupper : ‖@id ℂ w‖ ≤ C₁ * ‖v‖ := by
    let : ∀ z : ℂ, NormedAddCommGroup (TangentSpace 𝓘(ℝ, ℂ) z) :=
      normedAddCommGroupTangentSpaceVectorSpace
    let : ∀ z : ℂ, NormedSpace ℝ (TangentSpace 𝓘(ℝ, ℂ) z) := normedSpaceTangentSpaceVectorSpace
    exact (ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right hy1.le (norm_nonneg _))
  have hbase : y ∈ (trivializationAt ℂ (fun y : Y => TangentSpace 𝓘(ℝ, ℂ) y) x).baseSet := by
    simpa using hys
  have hclm : (trivializationAt ℂ (fun y : Y => TangentSpace 𝓘(ℝ, ℂ) y) x).continuousLinearMapAt
      ℝ y v = @id ℂ w := by
    rw [TangentBundle.continuousLinearMapAt_trivializationAt hys]
    rfl
  have hinv : v = (trivializationAt ℂ (fun y : Y => TangentSpace 𝓘(ℝ, ℂ) y) x).symmL ℝ y
      (@id ℂ w) := by
    rw [← hclm, Trivialization.symmL_continuousLinearMapAt _ hbase]
  have hlower : ‖v‖ ≤ C₂ * ‖@id ℂ w‖ := by
    conv_lhs => rw [hinv]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hy2.le (norm_nonneg _))
  have hσy := bgCoeff_pos hψ x ((chartAt ℂ x).map_source hys)
  have hbw : bgCoeff ψ y (chartAt ℂ y y) * ‖@id ℂ v‖ = bgCoeff ψ x (chartAt ℂ x y) * ‖@id ℂ w‖ :=
    hb
  constructor
  · rw [hbw]
    rw [inv_mul_le_iff₀ (by positivity)]
    calc bgCoeff ψ x (chartAt ℂ x y) * ‖@id ℂ w‖ ≤ 2 * s₀ * (C₁ * ‖v‖) := by
          gcongr
          · exact hy3.2.le
      _ = 2 * s₀ * C₁ * ‖v‖ := by ring
  · rw [hbw]
    calc ‖v‖ ≤ C₂ * ‖@id ℂ w‖ := hlower
      _ ≤ 2 * C₂ / s₀ * (bgCoeff ψ x (chartAt ℂ x y) * ‖@id ℂ w‖) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hs₀pos]
          have : s₀ ≤ 2 * bgCoeff ψ x (chartAt ℂ x y) := by linarith [hy3.1]
          calc C₂ * ‖@id ℂ w‖ * s₀ ≤ C₂ * ‖@id ℂ w‖ * (2 * bgCoeff ψ x (chartAt ℂ x y)) := by
                gcongr
            _ = 2 * C₂ * (bgCoeff ψ x (chartAt ℂ x y) * ‖@id ℂ w‖) := by ring

/-- **Global two-sided comparison of `g` with `ds₀`** on a compact Riemann surface:
`c · ds₀(v) ≤ ‖v‖_g ≤ C · ds₀(v)` with constants independent of charts. -/
theorem bg_comparison [CompactSpace Y] {ψ : PartitionOfUnity Y Y}
    (hψ : ψ.IsSubordinate fun i => (chartAt ℂ i).source) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (y : Y) (v : TangentSpace 𝓘(ℝ, ℂ) y),
      c * (bgCoeff ψ y (chartAt ℂ y y) * ‖@id ℂ v‖) ≤ ‖v‖ ∧
        ‖v‖ ≤ C * (bgCoeff ψ y (chartAt ℂ y y) * ‖@id ℂ v‖) := by
  classical
  choose c C hc hC hev using bg_comparison_local hψ
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover
    (fun x => {y | ∀ v : TangentSpace 𝓘(ℝ, ℂ) y,
      c x * (bgCoeff ψ y (chartAt ℂ y y) * ‖@id ℂ v‖) ≤ ‖v‖ ∧
        ‖v‖ ≤ C x * (bgCoeff ψ y (chartAt ℂ y y) * ‖@id ℂ v‖)}) fun x _ => hev x
  have hs1 : 0 ≤ ∑ x ∈ t, (c x)⁻¹ := Finset.sum_nonneg fun x _ => (inv_pos.2 (hc x)).le
  have hs2 : 0 ≤ ∑ x ∈ t, C x := Finset.sum_nonneg fun x _ => (hC x).le
  refine ⟨(1 + ∑ x ∈ t, (c x)⁻¹)⁻¹, 1 + ∑ x ∈ t, C x, inv_pos.2 (by linarith), by linarith,
    fun y v => ?_⟩
  obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.1 (ht.2 (mem_univ y))
  obtain ⟨h1, h2⟩ := hyx v
  have hb : 0 ≤ bgCoeff ψ y (chartAt ℂ y y) * ‖@id ℂ v‖ :=
    mul_nonneg (bgCoeff_pos hψ y ((chartAt ℂ y).map_source (mem_chart_source ℂ y))).le
      (norm_nonneg _)
  have hcx : (1 + ∑ x ∈ t, (c x)⁻¹)⁻¹ ≤ c x := by
    rw [inv_le_comm₀ (by linarith) (hc x)]
    have := Finset.single_le_sum (f := fun x => (c x)⁻¹) (fun x _ => (inv_pos.2 (hc x)).le) hxt
    linarith
  have hCx : C x ≤ 1 + ∑ x ∈ t, C x := by
    have := Finset.single_le_sum (f := C) (fun x _ => (hC x).le) hxt
    linarith
  exact ⟨(mul_le_mul_of_nonneg_right hcx hb).trans h1,
    h2.trans (mul_le_mul_of_nonneg_right hCx hb)⟩

end Comparison

end Thurston
