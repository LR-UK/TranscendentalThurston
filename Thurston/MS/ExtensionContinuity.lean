module

public import DouadyEarle.Extension

@[expose] public section

/-! # Joint continuity of the Douady–Earle extension on the closed disc

`extension_continuousOn_pair` (Li–Zhong archive) gives joint continuity of `(φ, z) ↦ E(φ)(z)` at
interior points `‖z‖ < 1`, and `extension_continuousAt_boundary` gives continuity in `z` at a
boundary point for a fixed `φ`. Here the boundary estimate is made quantitative
(`norm_extension_sub_lt_of_modulus`: the proof of `extension_continuousAt_boundary`, verbatim,
with the modulus of continuity of `φ` at `ξ` as a hypothesis), which yields joint continuity
at boundary points as well (`continuousWithinAt_extension_pair`).
-/

open MeasureTheory Real Set Complex Filter Topology

namespace Thurston.MS

/-- **Quantitative boundary continuity of `E`.** If `φ` moves the points of the arc
`dist ζ ξ < d` by less than `ε/8` from `φ ξ`, then `E(φ)` maps the closed-disc points within
`min (d/2) (d²/128)` of `ξ` to within `ε` of `φ ξ`. (The proof of
`extension_continuousAt_boundary`.) -/
theorem norm_extension_sub_lt_of_modulus (φ : Circle → Circle) (hφ : Function.Bijective φ)
    (hφc : Continuous φ) (ξ : Circle) {ε d : ℝ} (hε : 0 < ε) (hd : 0 < d)
    (hdspec : ∀ ζ : Circle, dist ζ ξ < d →
      dist ((φ ζ : Circle) : ℂ) ((φ ξ : Circle) : ℂ) < ε / 8)
    {z : ℂ} (hz1 : ‖z‖ ≤ 1) (hzn : ‖z - (ξ : ℂ)‖ < min (d / 2) (d ^ 2 / 128)) :
    ‖extension φ z - ((φ ξ : Circle) : ℂ)‖ < ε := by
  set ω : ℂ := ((φ ξ : Circle) : ℂ) with hωdef
  have hωnorm : ‖ω‖ = 1 := Circle.norm_coe _
  have hzd2 : ‖z - (ξ : ℂ)‖ < d / 2 := lt_of_lt_of_le hzn (min_le_left _ _)
  have hzd3 : ‖z - (ξ : ℂ)‖ < d ^ 2 / 128 := lt_of_lt_of_le hzn (min_le_right _ _)
  rcases lt_or_eq_of_le hz1 with hzlt | hzeq
  · -- `z ∈ D`: the concentration argument
    set w : ℂ := extension φ z with hwdef
    have hw : ‖w‖ < 1 := extension_mem_disk φ hφ hφc z hzlt
    by_contra hcon
    push Not at hcon
    have hεω : ε ≤ ‖ω - w‖ := by rwa [norm_sub_rev]
    have hbary : harmonicMeasureAvg z (fun ζ => diskAut w ((φ ζ : Circle) : ℂ)) = 0 :=
      (baryEq_iff_harmonicMeasureAvg φ z w).1 (extension_baryEq φ hφ hφc z hzlt)
    have hconst : harmonicMeasureAvg z (fun _ : Circle => diskAut w ω) = diskAut w ω := by
      have h := harmonicMeasureAvg_const_mul z (diskAut w ω) (fun _ : Circle => (1 : ℂ))
      simpa [harmonicMeasureAvg_const_one z hzlt] using h
    have hcd : Continuous fun ζ : Circle => diskAut w ((φ ζ : Circle) : ℂ) := by
      have hden : ∀ ζ : Circle, (1 : ℂ) - star w * ((φ ζ : Circle) : ℂ) ≠ 0 :=
        fun ζ => diskAut_denom_ne_zero _ _ hw (le_of_eq (Circle.norm_coe _))
      simp only [diskAut]
      exact Continuous.div (by fun_prop) (by fun_prop) hden
    have hdiff : harmonicMeasureAvg z (fun ζ => diskAut w ω - diskAut w ((φ ζ : Circle) : ℂ))
        = diskAut w ω := by
      rw [harmonicMeasureAvg_sub hzlt continuous_const hcd, hbary, hconst, sub_zero]
    set M : ℝ := 2 * ((1 - ‖z‖ ^ 2) / (d / 2) ^ 2) with hMdef
    have hz2nn : (0:ℝ) ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have hM0 : 0 ≤ M := by rw [hMdef]; positivity
    have hpt : ∀ θ : ℝ, ‖diskAut w ω - diskAut w ((φ (Circle.exp θ) : Circle) : ℂ)‖
        * poissonKernelDisk z (Circle.exp θ)
          ≤ (1 / 2) * poissonKernelDisk z (Circle.exp θ) + M := by
      intro θ
      set u : ℂ := ((φ (Circle.exp θ) : Circle) : ℂ) with hudef
      have hu1 : ‖u‖ = 1 := Circle.norm_coe _
      have hP0 : 0 ≤ poissonKernelDisk z ((Circle.exp θ : Circle) : ℂ) :=
        poissonKernelDisk_nonneg hzlt
      by_cases hgood : dist (Circle.exp θ) ξ < d
      · have huω : ‖u - ω‖ < ε / 8 := by
          have h := hdspec _ hgood
          rwa [dist_eq_norm] at h
        have hle : ‖diskAut w u - diskAut w ω‖ ≤ 4 * ‖u - ω‖ / ε :=
          norm_diskAut_sub_diskAut_le w hu1 hωnorm hw hε hεω (by linarith)
        have hhalf : ‖diskAut w ω - diskAut w u‖ ≤ 1 / 2 := by
          rw [norm_sub_rev]
          have h4 : 4 * ‖u - ω‖ / ε ≤ 1 / 2 := by rw [div_le_iff₀ hε]; linarith
          linarith
        nlinarith [hP0, hM0]
      · push Not at hgood
        have hgood' : d ≤ ‖((Circle.exp θ : Circle) : ℂ) - (ξ : ℂ)‖ := by
          rw [← dist_eq_norm]; exact hgood
        have hfar : d / 2 ≤ ‖z - ((Circle.exp θ : Circle) : ℂ)‖ := by
          have hsplit : ((Circle.exp θ : Circle) : ℂ) - (ξ : ℂ)
              = (((Circle.exp θ : Circle) : ℂ) - z) + (z - (ξ : ℂ)) := by ring
          have h3 := norm_add_le (((Circle.exp θ : Circle) : ℂ) - z) (z - (ξ : ℂ))
          rw [← hsplit] at h3
          rw [norm_sub_rev z]
          linarith [hgood']
        have hPle : poissonKernelDisk z ((Circle.exp θ : Circle) : ℂ)
            ≤ (1 - ‖z‖ ^ 2) / (d / 2) ^ 2 :=
          poissonKernelDisk_le_of_far hzlt (by linarith) hfar
        have hnle : ‖diskAut w ω - diskAut w u‖ ≤ 2 := by
          calc ‖diskAut w ω - diskAut w u‖ ≤ ‖diskAut w ω‖ + ‖diskAut w u‖ := norm_sub_le _ _
            _ = 2 := by rw [diskAut_norm_eq_one w ω hw hωnorm,
                diskAut_norm_eq_one w u hw hu1]; norm_num
        have hbad : ‖diskAut w ω - diskAut w u‖
            * poissonKernelDisk z ((Circle.exp θ : Circle) : ℂ) ≤ M := by
          rw [hMdef]
          nlinarith [norm_nonneg (diskAut w ω - diskAut w u), hP0, hPle, hnle]
        nlinarith [hP0]
    have hfin := harmonicMeasureAvg_norm_le_split
      (F := fun ζ : Circle => diskAut w ω - diskAut w ((φ ζ : Circle) : ℂ)) hzlt hpt
    rw [hdiff, diskAut_norm_eq_one w ω hw hωnorm] at hfin
    have hdd : (0:ℝ) < (d / 2) ^ 2 := by positivity
    have hq : (1:ℝ) / 4 ≤ (1 - ‖z‖ ^ 2) / (d / 2) ^ 2 := by rw [hMdef] at hfin; linarith
    rw [le_div_iff₀ hdd] at hq
    have hz2 : 1 - ‖z‖ ^ 2 ≤ 2 * ‖z - (ξ : ℂ)‖ := by
      have h1 : 1 - ‖z‖ ≤ ‖z - (ξ : ℂ)‖ := by
        have h := norm_sub_norm_le (ξ : ℂ) z
        rw [Circle.norm_coe] at h
        rw [norm_sub_rev]
        linarith
      nlinarith [norm_nonneg z, hzlt]
    nlinarith [hzd3, hz2, hq, mul_pos hd hd]
  · -- `z ∈ S¹`: the extension is `φ` there
    have hmem : z ∈ Submonoid.unitSphere ℂ := mem_sphere_zero_iff_norm.2 hzeq
    rw [extension_eq_boundary φ ⟨z, hmem⟩]
    have hdd : dist (⟨z, hmem⟩ : Circle) ξ < d := by
      show dist z (ξ : ℂ) < d
      rw [dist_eq_norm]
      linarith
    have h := hdspec _ hdd
    rw [dist_eq_norm] at h
    linarith

/-- **Joint continuity of `E` on the closed disc.** At every `(φ₀, z₀)` with `φ₀` bijective and
`‖z₀‖ ≤ 1`, `(φ, z) ↦ E(φ)(z)` is continuous within the bijections times the closed disc. -/
theorem continuousWithinAt_extension_pair (φ₀ : C(Circle, Circle))
    (hφ₀ : Function.Bijective φ₀) {z₀ : ℂ} (hz₀ : ‖z₀‖ ≤ 1) :
    ContinuousWithinAt (fun p : C(Circle, Circle) × ℂ => extension p.1 p.2)
      ({φ : C(Circle, Circle) | Function.Bijective φ} ×ˢ Metric.closedBall 0 1) (φ₀, z₀) := by
  rcases hz₀.lt_or_eq with hlt | heq
  · obtain ⟨V, G, hV, hmem, hG, hEq⟩ := extension_continuousOn_pair z₀ hlt φ₀ hφ₀
    have hsw : Continuous fun p : C(Circle, Circle) × ℂ => (p.2, p.1) := continuous_swap
    have hVp : {p : C(Circle, Circle) × ℂ | (p.2, p.1) ∈ V} ∈ 𝓝 (φ₀, z₀) :=
      hsw.continuousAt.preimage_mem_nhds (hV.mem_nhds hmem)
    have hball : {p : C(Circle, Circle) × ℂ | ‖p.2‖ < 1} ∈ 𝓝 (φ₀, z₀) :=
      (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).mem_nhds hlt
    have hGc : ContinuousAt (fun p : C(Circle, Circle) × ℂ => G (p.2, p.1)) (φ₀, z₀) :=
      ContinuousAt.comp (g := G) (f := fun p : C(Circle, Circle) × ℂ => (p.2, p.1))
        (x := (φ₀, z₀)) (hG.continuousAt (hV.mem_nhds hmem)) hsw.continuousAt
    have hval : extension φ₀ z₀ = G (z₀, φ₀) := hEq _ hmem hφ₀ hlt
    refine hGc.continuousWithinAt.congr_of_eventuallyEq ?_ hval
    filter_upwards [nhdsWithin_le_nhds hVp, nhdsWithin_le_nhds hball, self_mem_nhdsWithin]
      with p hpV hpb hpS
    exact hEq (p.2, p.1) hpV hpS.1 hpb
  · set ξ : Circle := ⟨z₀, mem_sphere_zero_iff_norm.2 heq⟩ with hξ
    have hξz : (ξ : ℂ) = z₀ := rfl
    have hval : extension φ₀ z₀ = ((φ₀ ξ : Circle) : ℂ) := extension_eq_boundary φ₀ ξ
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have hgc : Continuous fun ζ : Circle => ((φ₀ ζ : Circle) : ℂ) :=
      continuous_subtype_val.comp φ₀.continuous
    obtain ⟨d, hd, hdspec⟩ :=
      Metric.continuousAt_iff.1 (hgc.continuousAt (x := ξ)) (ε / 64) (by positivity)
    have hn1 : {p : C(Circle, Circle) × ℂ | dist p.1 φ₀ < ε / 64} ∈ 𝓝 (φ₀, z₀) :=
      (continuous_fst.tendsto (φ₀, z₀)).eventually (Metric.ball_mem_nhds φ₀ (by positivity))
    have hn2 : {p : C(Circle, Circle) × ℂ | dist p.2 z₀ < min (d / 2) (d ^ 2 / 128)} ∈
        𝓝 (φ₀, z₀) :=
      (continuous_snd.tendsto (φ₀, z₀)).eventually (Metric.ball_mem_nhds z₀ (by positivity))
    filter_upwards [nhdsWithin_le_nhds hn1, nhdsWithin_le_nhds hn2, self_mem_nhdsWithin]
      with p hp1 hp2 hpS
    have hcl : ∀ x : Circle, dist ((p.1 x : Circle) : ℂ) ((φ₀ x : Circle) : ℂ) < ε / 64 := by
      intro x
      have h : dist ((p.1 x : Circle) : ℂ) ((φ₀ x : Circle) : ℂ) ≤ dist p.1 φ₀ :=
        ContinuousMap.dist_apply_le_dist (f := p.1) (g := φ₀) x
      linarith
    have hmod : ∀ ζ : Circle, dist ζ ξ < d →
        dist ((p.1 ζ : Circle) : ℂ) ((p.1 ξ : Circle) : ℂ) < ε / 2 / 8 := by
      intro ζ hζ
      have h1 := hcl ζ
      have h2 := hdspec hζ
      have h3 := hcl ξ
      rw [dist_comm] at h3
      calc dist ((p.1 ζ : Circle) : ℂ) ((p.1 ξ : Circle) : ℂ)
          ≤ dist ((p.1 ζ : Circle) : ℂ) ((φ₀ ζ : Circle) : ℂ)
            + dist ((φ₀ ζ : Circle) : ℂ) ((φ₀ ξ : Circle) : ℂ)
            + dist ((φ₀ ξ : Circle) : ℂ) ((p.1 ξ : Circle) : ℂ) := dist_triangle4 _ _ _ _
        _ < ε / 2 / 8 := by linarith
    have hb := norm_extension_sub_lt_of_modulus p.1 hpS.1 p.1.continuous ξ (half_pos hε) hd
      hmod (mem_closedBall_zero_iff.1 hpS.2) (by rw [hξz, ← dist_eq_norm]; exact hp2)
    rw [hval, dist_eq_norm]
    have h3 := hcl ξ
    rw [dist_eq_norm] at h3
    calc ‖extension p.1 p.2 - ((φ₀ ξ : Circle) : ℂ)‖
        ≤ ‖extension p.1 p.2 - ((p.1 ξ : Circle) : ℂ)‖
          + ‖((p.1 ξ : Circle) : ℂ) - ((φ₀ ξ : Circle) : ℂ)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ε := by linarith

end Thurston.MS
