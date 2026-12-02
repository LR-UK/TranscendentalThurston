module

public import Thurston.Analysis.CircleAC

@[expose] public section

/-! # Local absolute continuity on almost every circle, for maps into surfaces (Q0002 L4(d))

Let `F` be continuous on the annulus `r₁ < |z| < r₂` with values in a Riemann surface, and let its
chart expressions `φ_x ∘ F` be quasiconformal on `{z ∈ A : F z ∈ dom φ_x}`. Then for almost every
`s ∈ (log r₁, log r₂)`, the circle `θ ↦ F(e^{s + iθ})` is locally absolutely continuous in charts:
every `θ₀` has a neighbourhood `[c, d]` mapped into a chart in which it is absolutely continuous.

**Proof.** Index closed log-polar rectangles by rational corners. For each rectangle lying in a
region `{w : F(e^w) ∈ dom φ_x}` of height `< 2π` (a chosen chart `x`), `φ_x ∘ F ∘ exp` is
quasiconformal near it (`isKQC_comp_conformal`), hence ACL (Li–Zhong `thm9_1_isACL`): almost every
vertical segment is absolutely continuous. Intersect over the countably many rectangles. Around any
point of a good circle there is a small rational rectangle in some chart region.

* `ae_locAC_circle`.
-/

open Set Complex MeasureTheory LiZhongQC Filter
open scoped Real Topology

noncomputable section

namespace Thurston

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]

/-- **Local absolute continuity in charts on almost every circle**, for a cover of the annulus by
open sets `N i`, each mapped into the chart at `X i`, on which the chart expression of `F` is
quasiconformal. -/
theorem ae_locAC_circle_of_cover {F : ℂ → M} {r₁ r₂ : ℝ} (h0 : 0 < r₁) (h12 : r₁ < r₂)
    {ι : Type*} (N : ι → Set ℂ) (X : ι → M) (hNo : ∀ i, IsOpen (N i))
    (hNsrc : ∀ i, N i ⊆ F ⁻¹' (chartAt ℂ (X i)).source)
    (hNqc : ∀ i, ∃ K : ℝ, IsKQC (fun z => chartAt ℂ (X i) (F z)) (N i) K)
    (hcover : ∀ z ∈ annulus r₁ r₂, ∃ i, z ∈ N i) :
    ∀ᵐ s : ℝ ∂(volume.restrict (Ioo (Real.log r₁) (Real.log r₂))), ∀ θ₀ : ℝ,
      ∃ (x : M) (c d : ℝ), c < θ₀ ∧ θ₀ < d ∧
        (∀ θ ∈ Icc c d, F (exp ((s : ℂ) + (θ : ℂ) * I)) ∈ (chartAt ℂ x).source) ∧
        AbsolutelyContinuousOnInterval (fun θ : ℝ => chartAt ℂ x (F (exp ((s : ℂ) + (θ : ℂ) * I))))
          c d := by
  classical
  set L₁ := Real.log r₁ with hL₁
  set L₂ := Real.log r₂ with hL₂
  set U : ι → Set ℂ := N with hU
  have hUo : ∀ i, IsOpen (U i) := hNo
  set D : ι → ℝ → ℝ → Set ℂ := fun x α β =>
    openRect L₁ L₂ (α - π / 2) (β + π / 2) ∩ exp ⁻¹' U x with hD
  have hDo : ∀ x α β, IsOpen (D x α β) := fun x α β =>
    (isOpen_openRect _ _ _ _).inter ((hUo x).preimage continuous_exp)
  set Good : ℚ × ℚ × ℚ × ℚ → Prop := fun q =>
    (q.1 : ℝ) < q.2.1 ∧ (q.2.2.1 : ℝ) < q.2.2.2 ∧ (q.2.2.2 : ℝ) - q.2.2.1 < π ∧
      ∃ x : ι, closedRect q.1 q.2.1 q.2.2.1 q.2.2.2 ⊆ D x q.2.2.1 q.2.2.2 with hGood
  -- the per-rectangle statements
  have hq : ∀ q : ℚ × ℚ × ℚ × ℚ, ∀ᵐ s : ℝ ∂(volume.restrict (Ioo L₁ L₂)), ∀ h : Good q,
      s ∈ Ioo (q.1 : ℝ) q.2.1 → AbsolutelyContinuousOnInterval
        (fun θ : ℝ => chartAt ℂ (X h.2.2.2.choose) (F (exp ((s : ℂ) + (θ : ℂ) * I))))
        q.2.2.1 q.2.2.2 := by
    intro q
    by_cases hG : Good q
    · obtain ⟨hcd, hαβ, hπ, hx⟩ := hG
      set x := hx.choose with hxdef
      have hR := hx.choose_spec
      obtain ⟨K, hK⟩ := hNqc x
      have hinj : InjOn exp (D x q.2.2.1 q.2.2.2) :=
        (injOn_exp_of_im (c := (q.2.2.1 : ℝ) - π / 2) (d := (q.2.2.2 : ℝ) + π / 2)
          (by linarith)).mono fun z (hz : z ∈ D x q.2.2.1 q.2.2.2) =>
            (show (q.2.2.1 : ℝ) - π / 2 < z.im ∧ z.im < (q.2.2.2 : ℝ) + π / 2 from
              ⟨hz.1.2.2.1, hz.1.2.2.2⟩)
      have hqcD : IsKQC ((fun z => chartAt ℂ (X x) (F z)) ∘ exp) (D x q.2.2.1 q.2.2.2) K :=
        isKQC_comp_conformal (hDo _ _ _) differentiable_exp.differentiableOn hinj
          (by rintro _ ⟨w, hw, rfl⟩; exact hw.2) hK
      have hacl := ((thm9_1_isACL hqcD).2 _ _ _ _ hcd hαβ hR).1
      have h2 := (ae_restrict_iff' measurableSet_Ioo).1 hacl
      refine ae_restrict_of_ae ?_
      filter_upwards [h2] with s hs h hsI
      exact hs hsI
    · exact Eventually.of_forall fun s h => absurd h hG
  have hall := ae_all_iff.2 hq
  filter_upwards [hall, ae_restrict_mem measurableSet_Ioo] with s hs hsI θ₀
  -- a small rational rectangle around `s + iθ₀`
  set w₀ : ℂ := (s : ℂ) + (θ₀ : ℂ) * I with hw₀
  have hw₀re : w₀.re = s := by simp [hw₀]
  have hw₀im : w₀.im = θ₀ := by simp [hw₀]
  have hexpw₀ : exp w₀ ∈ annulus r₁ r₂ := by
    show r₁ < ‖exp w₀‖ ∧ ‖exp w₀‖ < r₂
    rw [norm_exp, hw₀re]
    constructor
    · rw [← Real.exp_log h0]; exact Real.exp_lt_exp.2 hsI.1
    · rw [← Real.exp_log (h0.trans h12)]; exact Real.exp_lt_exp.2 hsI.2
  obtain ⟨x₀, hw₀U⟩ := hcover _ hexpw₀
  have hnhds : exp ⁻¹' U x₀ ∩ openRect L₁ L₂ (θ₀ - π / 2) (θ₀ + π / 2) ∈ 𝓝 w₀ :=
    inter_mem (((hUo x₀).preimage continuous_exp).mem_nhds hw₀U)
      ((isOpen_openRect _ _ _ _).mem_nhds ⟨by rw [hw₀re]; exact hsI.1, by rw [hw₀re]; exact hsI.2,
        by rw [hw₀im]; linarith [Real.pi_pos], by rw [hw₀im]; linarith [Real.pi_pos]⟩)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hnhds
  set η := min (ε / 2) (π / 4) with hη
  have hη0 : 0 < η := lt_min (by linarith) (by linarith [Real.pi_pos])
  have hηε : η ≤ ε / 2 := min_le_left _ _
  have hηπ : η ≤ π / 4 := min_le_right _ _
  obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn (show s - η / 2 < s by linarith)
  obtain ⟨d, hd1, hd2⟩ := exists_rat_btwn (show s < s + η / 2 by linarith)
  obtain ⟨α, hα1, hα2⟩ := exists_rat_btwn (show θ₀ - η / 2 < θ₀ by linarith)
  obtain ⟨β, hβ1, hβ2⟩ := exists_rat_btwn (show θ₀ < θ₀ + η / 2 by linarith)
  have hRball : closedRect c d α β ⊆ Metric.ball w₀ ε := by
    intro z hz
    obtain ⟨h1, h2, h3, h4⟩ := hz
    rw [Metric.mem_ball, dist_eq]
    have hre : |z.re - s| < η / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
    have him : |z.im - θ₀| < η / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
    calc ‖z - w₀‖ ≤ |(z - w₀).re| + |(z - w₀).im| := norm_le_abs_re_add_abs_im _
      _ = |z.re - s| + |z.im - θ₀| := by rw [sub_re, sub_im, hw₀re, hw₀im]
      _ < ε := by linarith
  have hGq : Good (c, d, α, β) := by
    refine ⟨by exact_mod_cast (hc2.trans hd1), by exact_mod_cast (hα2.trans hβ1),
      by push_cast; linarith [Real.pi_pos], x₀, fun z hz => ?_⟩
    have hzb := hball (hRball hz)
    obtain ⟨h1, h2, h3, h4⟩ := hz
    exact ⟨⟨hzb.2.1, hzb.2.2.1, by push_cast at h3 ⊢; linarith [Real.pi_pos],
      by push_cast at h4 ⊢; linarith [Real.pi_pos]⟩, hzb.1⟩
  set x := hGq.2.2.2.choose with hxdef
  have hR := hGq.2.2.2.choose_spec
  refine ⟨X x, α, β, hα2, hβ1, fun θ hθ => ?_, hs (c, d, α, β) hGq ⟨hc2, hd1⟩⟩
  have hmem : (s : ℂ) + (θ : ℂ) * I ∈ closedRect (c : ℝ) d α β := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> linarith [hθ.1, hθ.2]
  exact hNsrc x (hR hmem).2


/-- **Local absolute continuity in charts on almost every circle** (every chart expression
quasiconformal on its whole domain). -/
theorem ae_locAC_circle {F : ℂ → M} {r₁ r₂ : ℝ} (h0 : 0 < r₁) (h12 : r₁ < r₂)
    (hF : ContinuousOn F (annulus r₁ r₂))
    (hqc : ∀ x : M, ∃ K : ℝ, IsKQC (fun z => chartAt ℂ x (F z))
      (annulus r₁ r₂ ∩ F ⁻¹' (chartAt ℂ x).source) K) :
    ∀ᵐ s : ℝ ∂(volume.restrict (Ioo (Real.log r₁) (Real.log r₂))), ∀ θ₀ : ℝ,
      ∃ (x : M) (c d : ℝ), c < θ₀ ∧ θ₀ < d ∧
        (∀ θ ∈ Icc c d, F (exp ((s : ℂ) + (θ : ℂ) * I)) ∈ (chartAt ℂ x).source) ∧
        AbsolutelyContinuousOnInterval (fun θ : ℝ => chartAt ℂ x (F (exp ((s : ℂ) + (θ : ℂ) * I))))
          c d :=
  ae_locAC_circle_of_cover h0 h12 (fun x => annulus r₁ r₂ ∩ F ⁻¹' (chartAt ℂ x).source) id
    (fun x => hF.isOpen_inter_preimage (isOpen_annulus r₁ r₂) (chartAt ℂ x).open_source)
    (fun _ _ hz => hz.2) hqc (fun z hz => ⟨F z, hz, mem_chart_source ℂ (F z)⟩)

/-- **Local absolute continuity in charts on almost every circle**, from the local hypothesis:
near each point `z` of the annulus, the expression of `F` in the preferred chart at `F z` is
quasiconformal on an open neighbourhood. -/
theorem ae_locAC_circle_loc {F : ℂ → M} {r₁ r₂ : ℝ} (h0 : 0 < r₁) (h12 : r₁ < r₂)
    (hloc : ∀ z ∈ annulus r₁ r₂, ∃ N : Set ℂ, IsOpen N ∧ z ∈ N ∧
      N ⊆ F ⁻¹' (chartAt ℂ (F z)).source ∧
      ∃ K : ℝ, IsKQC (fun z' => chartAt ℂ (F z) (F z')) N K) :
    ∀ᵐ s : ℝ ∂(volume.restrict (Ioo (Real.log r₁) (Real.log r₂))), ∀ θ₀ : ℝ,
      ∃ (x : M) (c d : ℝ), c < θ₀ ∧ θ₀ < d ∧
        (∀ θ ∈ Icc c d, F (exp ((s : ℂ) + (θ : ℂ) * I)) ∈ (chartAt ℂ x).source) ∧
        AbsolutelyContinuousOnInterval (fun θ : ℝ => chartAt ℂ x (F (exp ((s : ℂ) + (θ : ℂ) * I))))
          c d := by
  choose N hNo hzN hNsrc hNqc using hloc
  exact ae_locAC_circle_of_cover h0 h12 (fun p : annulus r₁ r₂ => N p p.2)
    (fun p => F p) (fun p => hNo p p.2) (fun p => hNsrc p p.2) (fun p => hNqc p p.2)
    (fun z hz => ⟨⟨z, hz⟩, hzN z hz⟩)
end Thurston
