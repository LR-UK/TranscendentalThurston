module

public import Thurston.Cylinder.TrajectoryCostSurface
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import Thurston.Analysis.ACChord
public import Thurston.Analysis.WeightedLengthUpper

@[expose] public section

/-! # Background chords along chart segments (Q0002 step L4(c), first part)

On a Riemann surface `M` whose metric is the path metric of a Riemannian metric `g`, let
`‖v‖_g ≤ C ds₀(v)` (`bg_comparison`). If the segment `[z₀, z₁]` lies in the target of the chart at
`x` and `σ_x ≤ S` on it, then `d₀(φ_x⁻¹ z₀, φ_x⁻¹ z₁) ≤ C S |z₁ - z₀|`.

**Proof.** Tau Ceti `edist_le_of_norm_mfderiv_le` along the segment. The tangent vector
`v = dφ_x⁻¹(z₁ - z₀)` at `y = φ_x⁻¹ z` has `ds₀(v) = σ_x(z)|z₁ - z₀|` (`bg_ds0_chart`, and
`dφ_x ∘ dφ_x⁻¹ = id`).

* `edist_chart_symm_le`.
* `wLength_le_of_chartAC`: for `Γ` absolutely continuous in charts, `wLength w Γ ≤ C ∫ w(Γ) ds₀(Γ')`
  (Lebesgue number for the chart cover, `wLength_le_lintegral_of_local`, `bg_speed_chart`).
* `edist_chart_le_lintegral`: for `f = φ_x ∘ γ` absolutely continuous in the chart target,
  `d₀(γ s, γ t) ≤ C ∫_{(s,t]} σ_x(f)|f'|` (fine partitions, uniform continuity of `σ_x` on a compact
  neighbourhood of `f([s,t])`, the planar chord bound `ofReal_norm_sub_le_lintegral_deriv`).
-/

open Set Filter Topology LiZhongQC Bundle MeasureTheory
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

variable {M : Type*} [MetricSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ω M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, ℂ) x)] [IsManifold 𝓘(ℝ, ℂ) 1 M]
  [IsContinuousRiemannianBundle ℂ (fun x : M => TangentSpace 𝓘(ℝ, ℂ) x)]
  [IsRiemannianManifold 𝓘(ℝ, ℂ) M]

omit [IsContinuousRiemannianBundle ℂ (fun x : M => TangentSpace 𝓘(ℝ, ℂ) x)] in
/-- **Background chord along a chart segment.** -/
theorem edist_chart_symm_le {ψ : PartitionOfUnity M M}
    (hψ : ψ.IsSubordinate fun i => (chartAt ℂ i).source) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ (y : M) (v : TangentSpace 𝓘(ℝ, ℂ) y),
      ‖v‖ ≤ C * (bgCoeff ψ y (chartAt ℂ y y) * ‖@id ℂ v‖))
    {x : M} {z₀ z₁ : ℂ} (hseg : segment ℝ z₀ z₁ ⊆ (chartAt ℂ x).target) {S : ℝ}
    (hS : ∀ z ∈ segment ℝ z₀ z₁, bgCoeff ψ x z ≤ S) :
    edist ((chartAt ℂ x).symm z₀) ((chartAt ℂ x).symm z₁) ≤
      ENNReal.ofReal (C * S * ‖z₁ - z₀‖) := by
  have hext : ((extChartAt 𝓘(ℝ, ℂ) x).symm : ℂ → M) = (chartAt ℂ x).symm := by
    ext z; simp
  have htgt : (extChartAt 𝓘(ℝ, ℂ) x).target = (chartAt ℂ x).target := by
    simp
  rw [← hext]
  refine TauCeti.IsRiemannianManifold.edist_le_of_norm_mfderiv_le (I := 𝓘(ℝ, ℂ))
    (fun z hz => ?_) (fun z hz => ?_)
  · have hzt : z ∈ (extChartAt 𝓘(ℝ, ℂ) x).target := by rw [htgt]; exact hseg hz
    exact (contMDiffOn_extChartAt_symm x).contMDiffAt
      ((htgt ▸ (chartAt ℂ x).open_target : IsOpen (extChartAt 𝓘(ℝ, ℂ) x).target).mem_nhds hzt)
  · have hzt : z ∈ (chartAt ℂ x).target := hseg hz
    have hzt' : z ∈ (extChartAt 𝓘(ℝ, ℂ) x).target := by rw [htgt]; exact hzt
    set y := (extChartAt 𝓘(ℝ, ℂ) x).symm z with hy
    have hyc : y = (chartAt ℂ x).symm z := by rw [hy, hext]
    have hys : y ∈ (chartAt ℂ x).source := by rw [hyc]; exact (chartAt ℂ x).map_target hzt
    have hxy : chartAt ℂ x y = z := by rw [hyc]; exact (chartAt ℂ x).right_inv hzt
    set v : TangentSpace 𝓘(ℝ, ℂ) y := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) x).symm z
      (z₁ - z₀) with hv
    have hcomp : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) x) y v = z₁ - z₀ := by
      have h := congrArg (fun L => L (z₁ - z₀))
        (mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := 𝓘(ℝ, ℂ)) hzt')
      simp only [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at h
      exact h
    have hds := bg_ds0_chart hψ hys (@id ℂ v)
    have hb := hC y v
    rw [hds] at hb
    simp only [id] at hb hcomp
    rw [hcomp, hxy] at hb
    calc ‖v‖ ≤ C * (bgCoeff ψ x z * ‖z₁ - z₀‖) := hb
      _ ≤ C * S * ‖z₁ - z₀‖ := by
          rw [mul_assoc]; gcongr; exact hS z hz


omit [IsContinuousRiemannianBundle ℂ (fun x : M => TangentSpace 𝓘(ℝ, ℂ) x)] in
/-- **Background chord of an absolutely continuous chart curve.** If `f = φ_x ∘ γ` is absolutely
continuous on `[s, t]` with values in the chart target, then
`d₀(γ s, γ t) ≤ C ∫_{(s,t]} σ_x(f) |f'|`. -/
theorem edist_chart_le_lintegral {ψ : PartitionOfUnity M M}
    (hψ : ψ.IsSubordinate fun i => (chartAt ℂ i).source) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ (y : M) (v : TangentSpace 𝓘(ℝ, ℂ) y),
      ‖v‖ ≤ C * (bgCoeff ψ y (chartAt ℂ y y) * ‖@id ℂ v‖))
    {x : M} {f : ℝ → ℂ} {s t : ℝ} (hst : s ≤ t) (hf : AbsolutelyContinuousOnInterval f s t)
    (hft : ∀ r ∈ Icc s t, f r ∈ (chartAt ℂ x).target) :
    edist ((chartAt ℂ x).symm (f s)) ((chartAt ℂ x).symm (f t)) ≤
      ENNReal.ofReal C * ∫⁻ r in Ioc s t, ENNReal.ofReal (bgCoeff ψ x (f r)) * ‖deriv f r‖ₑ := by
  classical
  have hfc : ContinuousOn f (Icc s t) := by
    have := hf.continuousOn; rwa [uIcc_of_le hst] at this
  set K := f '' Icc s t with hKdef
  have hK : IsCompact K := isCompact_Icc.image_of_continuousOn hfc
  have hKt : K ⊆ (chartAt ℂ x).target := by rintro _ ⟨r, hr, rfl⟩; exact hft r hr
  obtain ⟨δ₀, hδ₀, hδ₀t⟩ := hK.exists_cthickening_subset_open (chartAt ℂ x).open_target hKt
  set L := Metric.cthickening δ₀ K with hLdef
  have hL : IsCompact L := hK.cthickening
  have hσc : ContinuousOn (bgCoeff ψ x) L := (bgCoeff_continuousOn hψ x).mono hδ₀t
  set e : ℝ → ℝ≥0∞ := fun r => ‖deriv f r‖ₑ with he
  have hem : Measurable e := (measurable_deriv f).eNorm
  set I := ∫⁻ r in Ioc s t, e r with hI
  set J := ∫⁻ r in Ioc s t, ENNReal.ofReal (bgCoeff ψ x (f r)) * e r with hJ
  have hσnn : ∀ r ∈ Icc s t, 0 ≤ bgCoeff ψ x (f r) := fun r hr =>
    (bgCoeff_pos hψ x (hft r hr)).le
  have key : ∀ θ : ℝ, 0 < θ → edist ((chartAt ℂ x).symm (f s)) ((chartAt ℂ x).symm (f t)) ≤
      ENNReal.ofReal C * (J + ENNReal.ofReal θ * I) := by
    intro θ hθ
    obtain ⟨δσ, hδσ, hUσ⟩ := Metric.uniformContinuousOn_iff.1
      (hL.uniformContinuousOn_of_continuous hσc) (θ / 2) (by positivity)
    set ρ := min δ₀ δσ with hρ
    have hρ0 : 0 < ρ := lt_min hδ₀ hδσ
    obtain ⟨δ₁, hδ₁, hUf⟩ := Metric.uniformContinuousOn_iff.1
      (isCompact_Icc.uniformContinuousOn_of_continuous hfc) ρ hρ0
    obtain ⟨N, hN⟩ := exists_nat_gt ((t - s) / δ₁)
    set N' : ℕ := N + 1 with hN'
    have hN'pos : (0 : ℝ) < N' := by positivity
    set h : ℝ := (t - s) / N' with hh
    have hh0 : 0 ≤ h := div_nonneg (by linarith) hN'pos.le
    have hhδ : h < δ₁ := by
      rw [hh, div_lt_iff₀ hN'pos]
      have := (div_lt_iff₀ hδ₁).1 hN
      push_cast [hN']
      nlinarith
    set tk : ℕ → ℝ := fun k => s + k * h with htk
    have htkmono : Monotone tk := fun i j hij => by simp only [htk]; gcongr
    have htk0 : tk 0 = s := by simp [htk]
    have htkN : tk N' = t := by simp only [htk, hh]; field_simp; ring
    have htkmem : ∀ k ≤ N', tk k ∈ Icc s t := fun k hk => by
      refine ⟨by simp only [htk]; nlinarith, ?_⟩
      have : tk k ≤ tk N' := htkmono hk
      rwa [htkN] at this
    have hlen : ∀ k, tk (k + 1) - tk k = h := fun k => by simp only [htk]; push_cast; ring
    set F : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (bgCoeff ψ x (f r) + θ) * e r with hF
    have hpiece : ∀ k < N', edist ((chartAt ℂ x).symm (f (tk k)))
        ((chartAt ℂ x).symm (f (tk (k + 1)))) ≤
        ENNReal.ofReal C * ∫⁻ r in Ioc (tk k) (tk (k + 1)), F r := by
      intro k hk
      have hk0 := htkmem k hk.le
      have hk1 := htkmem (k + 1) hk
      have hkk : tk k ≤ tk (k + 1) := htkmono k.le_succ
      have hsub : Icc (tk k) (tk (k + 1)) ⊆ Icc s t := Icc_subset_Icc hk0.1 hk1.2
      set z := f (tk k) with hz
      have hzK : z ∈ K := ⟨_, hk0, rfl⟩
      have hzL : z ∈ L := Metric.self_subset_cthickening K hzK
      have hball : ∀ w, dist w z < ρ → w ∈ L := fun w hw =>
        Metric.mem_cthickening_of_dist_le w z δ₀ K hzK (hw.le.trans (min_le_left _ _))
      have hnear : ∀ r ∈ Icc (tk k) (tk (k + 1)), dist (f r) z < ρ := fun r hr =>
        hUf r (hsub hr) (tk k) hk0 (by
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith [hr.1, hr.2, hlen k])
      have hseg : segment ℝ z (f (tk (k + 1))) ⊆ Metric.ball z ρ :=
        (convex_ball z ρ).segment_subset (Metric.mem_ball_self hρ0)
          (Metric.mem_ball.2 (hnear _ ⟨hkk, le_rfl⟩))
      have hS : ∀ w ∈ segment ℝ z (f (tk (k + 1))), bgCoeff ψ x w ≤ bgCoeff ψ x z + θ / 2 :=
        fun w hw => by
          have hwz := Metric.mem_ball.1 (hseg hw)
          have := hUσ w (hball w hwz) z hzL (hwz.trans_le (min_le_right _ _))
          rw [Real.dist_eq, abs_lt] at this
          linarith
      have hchord := edist_chart_symm_le hψ hC0 hC
        (fun w hw => hδ₀t (hball w (Metric.mem_ball.1 (hseg hw)))) hS
      have hac : ENNReal.ofReal ‖f (tk (k + 1)) - z‖ ≤ ∫⁻ r in Ioc (tk k) (tk (k + 1)), e r :=
        ofReal_norm_sub_le_lintegral_deriv hkk (hf.mono (by
          rw [uIcc_of_le hkk, uIcc_of_le hst]; exact hsub))
      have hSnn : 0 ≤ bgCoeff ψ x z + θ / 2 := by
        have := (bgCoeff_pos hψ x (hKt hzK)).le; positivity
      calc edist ((chartAt ℂ x).symm z) ((chartAt ℂ x).symm (f (tk (k + 1))))
          ≤ ENNReal.ofReal (C * (bgCoeff ψ x z + θ / 2) * ‖f (tk (k + 1)) - z‖) := hchord
        _ = ENNReal.ofReal C * (ENNReal.ofReal (bgCoeff ψ x z + θ / 2) *
              ENNReal.ofReal ‖f (tk (k + 1)) - z‖) := by
            rw [ENNReal.ofReal_mul (mul_nonneg hC0 hSnn), ENNReal.ofReal_mul hC0, mul_assoc]
        _ ≤ ENNReal.ofReal C * (ENNReal.ofReal (bgCoeff ψ x z + θ / 2) *
              ∫⁻ r in Ioc (tk k) (tk (k + 1)), e r) := by gcongr
        _ = ENNReal.ofReal C * ∫⁻ r in Ioc (tk k) (tk (k + 1)),
              ENNReal.ofReal (bgCoeff ψ x z + θ / 2) * e r := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ ENNReal.ofReal C * ∫⁻ r in Ioc (tk k) (tk (k + 1)), F r := by
            refine mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioc fun r hr => ?_)
            have hrI : r ∈ Icc (tk k) (tk (k + 1)) := Ioc_subset_Icc_self hr
            have := hUσ (f r) (Metric.self_subset_cthickening K ⟨r, hsub hrI, rfl⟩) z hzL
              ((hnear r hrI).trans_le (min_le_right _ _))
            rw [Real.dist_eq, abs_lt] at this
            exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl
    have hsplit : ∀ n, ∑ k ∈ Finset.range n, ∫⁻ r in Ioc (tk k) (tk (k + 1)), F r =
        ∫⁻ r in Ioc (tk 0) (tk n), F r := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih, ← lintegral_union measurableSet_Ioc
          (Ioc_disjoint_Ioc_of_le le_rfl), Ioc_union_Ioc_eq_Ioc (htkmono (Nat.zero_le n))
          (htkmono n.le_succ)]
    have hmeas : AEMeasurable (fun r => ENNReal.ofReal (bgCoeff ψ x (f r)) * e r)
        (volume.restrict (Ioc s t)) := by
      refine AEMeasurable.mul ?_ hem.aemeasurable
      exact ((ENNReal.continuous_ofReal.comp_continuousOn ((bgCoeff_continuousOn hψ x).comp hfc
        fun r hr => hft r hr)).aemeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
    calc edist ((chartAt ℂ x).symm (f s)) ((chartAt ℂ x).symm (f t))
        = edist ((chartAt ℂ x).symm (f (tk 0))) ((chartAt ℂ x).symm (f (tk N'))) := by
          rw [htk0, htkN]
      _ ≤ ∑ k ∈ Finset.range N', edist ((chartAt ℂ x).symm (f (tk k)))
            ((chartAt ℂ x).symm (f (tk (k + 1)))) :=
          edist_le_range_sum_edist (fun k => (chartAt ℂ x).symm (f (tk k))) N'
      _ ≤ ∑ k ∈ Finset.range N', ENNReal.ofReal C * ∫⁻ r in Ioc (tk k) (tk (k + 1)), F r :=
          Finset.sum_le_sum fun k hk => hpiece k (Finset.mem_range.1 hk)
      _ = ENNReal.ofReal C * ∫⁻ r in Ioc s t, F r := by
          rw [← Finset.mul_sum, hsplit N', htk0, htkN]
      _ = ENNReal.ofReal C * (J + ENNReal.ofReal θ * I) := by
          congr 1
          rw [setLIntegral_congr_fun measurableSet_Ioc (g := fun r =>
            ENNReal.ofReal (bgCoeff ψ x (f r)) * e r + ENNReal.ofReal θ * e r) (fun r hr => by
              simp only [hF]
              rw [ENNReal.ofReal_add (hσnn r (Ioc_subset_Icc_self hr)) hθ.le, add_mul]),
            lintegral_add_left' hmeas, lintegral_const_mul _ hem]
  by_cases hItop : I = ⊤
  · obtain ⟨zm, hzm, hmin⟩ := hK.exists_isMinOn ((nonempty_Icc.2 hst).image f)
      ((bgCoeff_continuousOn hψ x).mono hKt)
    have hm : 0 < bgCoeff ψ x zm := bgCoeff_pos hψ x (hKt hzm)
    have hJ' : ENNReal.ofReal (bgCoeff ψ x zm) * I ≤ J := by
      rw [hI, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' measurableSet_Ioc fun r hr => ?_
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hmin ⟨r, Ioc_subset_Icc_self hr, rfl⟩)) le_rfl
    rw [hItop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hm).ne', top_le_iff] at hJ'
    have := key 1 one_pos
    rw [hJ'] at this ⊢
    rwa [top_add] at this
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    set Ir := I.toReal with hIr
    have hIr0 : 0 ≤ Ir := ENNReal.toReal_nonneg
    set θ : ℝ := ε / (C * Ir + 1) with hθ
    have hθ0 : 0 < θ := div_pos (by exact_mod_cast hε) (by positivity)
    calc edist ((chartAt ℂ x).symm (f s)) ((chartAt ℂ x).symm (f t))
        ≤ ENNReal.ofReal C * (J + ENNReal.ofReal θ * I) := key θ hθ0
      _ = ENNReal.ofReal C * J + ENNReal.ofReal (C * θ * Ir) := by
          rw [mul_add, ENNReal.ofReal_mul (mul_nonneg hC0 hθ0.le), ENNReal.ofReal_mul hC0, hIr,
            ENNReal.ofReal_toReal hItop, mul_assoc]
      _ ≤ ENNReal.ofReal C * J + ε := by
          gcongr
          rw [← ENNReal.ofReal_coe_nnreal]
          refine ENNReal.ofReal_le_ofReal ?_
          have hden : 0 < C * Ir + 1 := by positivity
          rw [show C * θ * Ir = ε * ((C * Ir) / (C * Ir + 1)) by rw [hθ]; field_simp]
          exact mul_le_of_le_one_right (by positivity) ((div_le_one hden).2 (by linarith))


omit [IsContinuousRiemannianBundle ℂ (fun x : M => TangentSpace 𝓘(ℝ, ℂ) x)] in
/-- **Weighted length of a curve absolutely continuous in charts on short intervals.** With
`‖v‖_g ≤ C ds₀(v)`, if every parameter interval of length `< δ` is mapped into a chart in which
`Γ` is absolutely continuous, then `wLength w Γ ≤ C ∫ w(Γ) ds₀(Γ')`. -/
theorem wLength_le_of_shortAC {ψ : PartitionOfUnity M M}
    (hψ : ψ.IsSubordinate fun i => (chartAt ℂ i).source) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ (y : M) (v : TangentSpace 𝓘(ℝ, ℂ) y),
      ‖v‖ ≤ C * (bgCoeff ψ y (chartAt ℂ y y) * ‖@id ℂ v‖))
    (w : M → ℝ≥0∞) {Γ : ℝ → M} (hΓ : Continuous Γ) {a b : ℝ} [Fact (a ≤ b)]
    {δ : ℝ} (hδ : 0 < δ)
    (hshort : ∀ s t : ℝ, a ≤ s → s ≤ t → t ≤ b → t - s < δ → ∃ x : M,
      (∀ r ∈ Icc s t, Γ r ∈ (chartAt ℂ x).source) ∧
      AbsolutelyContinuousOnInterval (fun r => chartAt ℂ x (Γ r)) s t) :
    wLength w ((ContinuousMap.mk Γ hΓ).restrict (Icc a b)) ≤
      ENNReal.ofReal C * ∫⁻ r in Icc a b, w (Γ r) *
        (ENNReal.ofReal (bgCoeff ψ (Γ r) (chartAt ℂ (Γ r) (Γ r))) *
          ‖deriv (fun r' => chartAt ℂ (Γ r) (Γ r')) r‖ₑ) := by
  set G : ℝ → ℝ≥0∞ := fun r => w (Γ r) *
    (ENNReal.ofReal (bgCoeff ψ (Γ r) (chartAt ℂ (Γ r) (Γ r))) *
      ‖deriv (fun r' => chartAt ℂ (Γ r) (Γ r')) r‖ₑ) with hG
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine wLength_le_lintegral_of_local w _ hδ fun s t hst hlt => ?_
  have hst' : (s : ℝ) ≤ t := hst
  obtain ⟨x, hsrc, hfac⟩ := hshort s t s.2.1 hst' t.2.2 hlt
  set f : ℝ → ℂ := fun r => chartAt ℂ x (Γ r) with hf
  have hft : ∀ r ∈ Icc (s : ℝ) t, f r ∈ (chartAt ℂ x).target := fun r hr =>
    (chartAt ℂ x).map_source (hsrc r hr)
  have hchord := edist_chart_le_lintegral hψ hC0 hC hst' hfac hft
  have hsymm : ∀ r ∈ Icc (s : ℝ) t, (chartAt ℂ x).symm (f r) = Γ r := fun r hr =>
    (chartAt ℂ x).left_inv (hsrc r hr)
  rw [hsymm s ⟨le_rfl, hst'⟩, hsymm t ⟨hst', le_rfl⟩] at hchord
  set Iw := ⨅ r ∈ Icc s t, w (((ContinuousMap.mk Γ hΓ).restrict (Icc a b)) r) with hIw
  have hIw_le : ∀ r ∈ Ioc (s : ℝ) t, Iw ≤ w (Γ r) := fun r hr => by
    have hr' : r ∈ Icc a b := ⟨s.2.1.trans hr.1.le, hr.2.trans t.2.2⟩
    exact iInf₂_le (⟨r, hr'⟩ : Icc a b) ⟨hr.1.le, hr.2⟩
  calc wTerm w s t (Icc s t) ((ContinuousMap.mk Γ hΓ).restrict (Icc a b))
      = Iw * edist (Γ s) (Γ t) := rfl
    _ ≤ Iw * (ENNReal.ofReal C * ∫⁻ r in Ioc (s : ℝ) t,
          ENNReal.ofReal (bgCoeff ψ x (f r)) * ‖deriv f r‖ₑ) := by gcongr
    _ = ENNReal.ofReal C * (Iw * ∫⁻ r in Ioc (s : ℝ) t,
          ENNReal.ofReal (bgCoeff ψ x (f r)) * ‖deriv f r‖ₑ) := by ring
    _ ≤ ENNReal.ofReal C * ∫⁻ r in Ioc (s : ℝ) t,
          Iw * (ENNReal.ofReal (bgCoeff ψ x (f r)) * ‖deriv f r‖ₑ) := by
        gcongr; exact lintegral_const_mul_le _ _
    _ ≤ ENNReal.ofReal C * ∫⁻ r in Ioc (s : ℝ) t, G r := by
        refine mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioc fun r hr => ?_)
        have hrI : r ∈ Icc (s : ℝ) t := Ioc_subset_Icc_self hr
        rw [hG]
        simp only
        rw [← bg_speed_chart hψ hΓ.continuousAt (hsrc r hrI)]
        exact mul_le_mul' (hIw_le r hr) le_rfl
    _ = ∫⁻ r in Ioc (s : ℝ) t, ENNReal.ofReal C * G r := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

omit [IsContinuousRiemannianBundle ℂ (fun x : M => TangentSpace 𝓘(ℝ, ℂ) x)] in
/-- **Weighted length of a curve absolutely continuous in charts.** If `φ_x ∘ Γ` is absolutely
continuous on every subinterval mapped into the chart source, then
`wLength w Γ ≤ C ∫ w(Γ) ds₀(Γ')` (Lebesgue number of the chart cover). -/
theorem wLength_le_of_chartAC {ψ : PartitionOfUnity M M}
    (hψ : ψ.IsSubordinate fun i => (chartAt ℂ i).source) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ (y : M) (v : TangentSpace 𝓘(ℝ, ℂ) y),
      ‖v‖ ≤ C * (bgCoeff ψ y (chartAt ℂ y y) * ‖@id ℂ v‖))
    (w : M → ℝ≥0∞) {Γ : ℝ → M} (hΓ : Continuous Γ) {a b : ℝ} [Fact (a ≤ b)]
    (hac : ∀ (x : M) (s t : ℝ), a ≤ s → s ≤ t → t ≤ b →
      (∀ r ∈ Icc s t, Γ r ∈ (chartAt ℂ x).source) →
      AbsolutelyContinuousOnInterval (fun r => chartAt ℂ x (Γ r)) s t) :
    wLength w ((ContinuousMap.mk Γ hΓ).restrict (Icc a b)) ≤
      ENNReal.ofReal C * ∫⁻ r in Icc a b, w (Γ r) *
        (ENNReal.ofReal (bgCoeff ψ (Γ r) (chartAt ℂ (Γ r) (Γ r))) *
          ‖deriv (fun r' => chartAt ℂ (Γ r) (Γ r')) r‖ₑ) := by
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := a) (b := b))
    (c := fun x : M => Γ ⁻¹' (chartAt ℂ x).source)
    (fun x => (chartAt ℂ x).open_source.preimage hΓ)
    (fun r _ => mem_iUnion.2 ⟨Γ r, mem_chart_source ℂ (Γ r)⟩)
  refine wLength_le_of_shortAC hψ hC0 hC w hΓ hδ fun s t has hst htb hlt => ?_
  obtain ⟨x, hx⟩ := hleb s ⟨has, hst.trans htb⟩
  have hsrc : ∀ r ∈ Icc s t, Γ r ∈ (chartAt ℂ x).source := fun r hr => hx (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])
  exact ⟨x, hsrc, hac x s t has hst htb hsrc⟩

omit [IsContinuousRiemannianBundle ℂ (fun x : M => TangentSpace 𝓘(ℝ, ℂ) x)] in
/-- **Weighted length of a curve locally absolutely continuous in charts.** If every parameter
`r₀ ∈ [a, b]` has a neighbourhood `[c, d]` mapped into a chart in which `Γ` is absolutely
continuous, then `wLength w Γ ≤ C ∫ w(Γ) ds₀(Γ')` (Lebesgue number of the interval cover). -/
theorem wLength_le_of_locAC {ψ : PartitionOfUnity M M}
    (hψ : ψ.IsSubordinate fun i => (chartAt ℂ i).source) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ (y : M) (v : TangentSpace 𝓘(ℝ, ℂ) y),
      ‖v‖ ≤ C * (bgCoeff ψ y (chartAt ℂ y y) * ‖@id ℂ v‖))
    (w : M → ℝ≥0∞) {Γ : ℝ → M} (hΓ : Continuous Γ) {a b : ℝ} [Fact (a ≤ b)]
    (hloc : ∀ r₀ ∈ Icc a b, ∃ (x : M) (c d : ℝ), c < r₀ ∧ r₀ < d ∧
      (∀ r ∈ Icc c d, Γ r ∈ (chartAt ℂ x).source) ∧
      AbsolutelyContinuousOnInterval (fun r => chartAt ℂ x (Γ r)) c d) :
    wLength w ((ContinuousMap.mk Γ hΓ).restrict (Icc a b)) ≤
      ENNReal.ofReal C * ∫⁻ r in Icc a b, w (Γ r) *
        (ENNReal.ofReal (bgCoeff ψ (Γ r) (chartAt ℂ (Γ r) (Γ r))) *
          ‖deriv (fun r' => chartAt ℂ (Γ r) (Γ r')) r‖ₑ) := by
  choose X c d hc hd hsrc hac using hloc
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := a) (b := b))
    (c := fun i : Icc a b => Ioo (c i i.2) (d i i.2)) (fun i => isOpen_Ioo)
    (fun r hr => mem_iUnion.2 ⟨⟨r, hr⟩, hc r hr, hd r hr⟩)
  refine wLength_le_of_shortAC hψ hC0 hC w hΓ hδ fun s t has hst htb hlt => ?_
  obtain ⟨i, hi⟩ := hleb s ⟨has, hst.trans htb⟩
  have hsub : Icc s t ⊆ Icc (c i i.2) (d i i.2) := fun r hr => Ioo_subset_Icc_self (hi (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2]))
  refine ⟨X i i.2, fun r hr => hsrc i i.2 r (hsub hr), (hac i i.2).mono ?_⟩
  rw [uIcc_of_le hst, uIcc_of_le ((hc i i.2).le.trans (hd i i.2).le)]
  exact hsub
end Thurston
