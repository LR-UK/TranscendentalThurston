module

public import Thurston.Cylinder.LeafLoop
public import Thurston.Cylinder.CylinderData
public import Mathlib.Topology.Algebra.Order.Archimedean

@[expose] public section

/-! # The natural period of a closed flat trajectory -/

open Set Filter Topology LiZhongQC
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

/-- A periodic unit-speed trajectory has a positive period generating all return times.
In particular its real parametrisation is injective modulo this period. -/
theorem exists_primitive_period_of_traj {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q)
    {c : C(ℝ, X)} (hc : s26v_IsTraj q c) {D : ℝ} (hD : D ≠ 0) (hDc : Function.Periodic c D) :
    ∃ ℓ > 0, Function.Periodic c ℓ ∧ ∀ t s : ℝ, c t = c s → ∃ m : ℤ, s = t + m * ℓ := by
  let P : AddSubgroup ℝ :=
    { carrier := {t | Function.Periodic c t}
      zero_mem' := by intro t; simp
      add_mem' := fun h₁ h₂ => Function.Periodic.add_period h₁ h₂
      neg_mem' := fun h => Function.Periodic.neg h }
  have hnd : ¬ Dense (P : Set ℝ) := by
    intro hden
    have hsub : (P : Set ℝ) ⊆ {t | c t = c 0} :=
      fun t ht => (show Function.Periodic c t from ht).eq
    have hcl : IsClosed {t | c t = c 0} := isClosed_eq c.continuous continuous_const
    have hconst : ∀ t, c t = c 0 := fun t => closure_minimal hsub hcl (hden t)
    exact traj_not_fold hq hc 0 fun u => (hconst (0 + u)).trans (hconst (0 - u)).symm
  have hcyc := (AddSubgroup.dense_or_isCyclic P).resolve_left hnd
  obtain ⟨a, ha⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq P).mp hcyc
  have hDP : D ∈ P := hDc
  have ha0 : a ≠ 0 := by
    intro he
    rw [← ha, he] at hDP
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 hDP
    exact hD (by simpa using hm.symm)
  let ℓ := |a|
  have hℓ : 0 < ℓ := abs_pos.mpr ha0
  have hP : AddSubgroup.zmultiples ℓ = P := by
    by_cases h : 0 ≤ a
    · simpa [ℓ, abs_of_nonneg h] using ha
    · rw [show ℓ = -a from abs_of_neg (lt_of_not_ge h), AddSubgroup.zmultiples_neg, ha]
  have hℓP : ℓ ∈ P := by rw [← hP]; exact AddSubgroup.mem_zmultiples ℓ
  refine ⟨ℓ, hℓ, hℓP, fun t s hs => ?_⟩
  have hd : s - t ∈ P := traj_periodic_of_eq hq hc (a := t) (D := s - t) (by
    rw [show t + (s - t) = s by ring, hs])
  rw [← hP] at hd
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 hd
  rw [zsmul_eq_mul] at hm
  exact ⟨m, by linarith⟩

/-- The natural-coordinate development of a periodic trajectory agrees with its translate
on the overlap at the end of one period. -/
theorem periodic_development_eq_on_overlap {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q)
    {c : ℝ → X} {ℓ ρ : ℝ} (hℓ : 0 < ℓ) (hρ : 0 < ρ) (hc : Function.Periodic c ℓ)
    {G : ℂ → X} (hdev : s26v_a_IsDev q c 0 ℓ ρ G) :
    ∀ z : ℂ, z.re ∈ Ioo (-ρ) ρ → z.im ∈ Ioo (-ρ) ρ → G (z + ℓ) = G z := by
  let O : Set ℂ := {z | z.re ∈ Ioo (-ρ) ρ ∧ z.im ∈ Ioo (-ρ) ρ}
  have hOo : IsOpen O := by
    simpa [O] using s26v_a_isOpen_rect 0 0 ρ
  have hOc : IsPreconnected O := by
    simpa [O] using (s26v_a_convex_rect 0 0 ρ).isPreconnected
  have h0 : (0 : ℂ) ∈ O := by
    simp [O, hρ]
  have hreal : ∀ᶠ x : ℝ in 𝓝 0, G ((x : ℂ) + ℓ) = G x := by
    filter_upwards [isOpen_Ioo.mem_nhds
      (show (0 : ℝ) ∈ Ioo (-ρ) ρ from ⟨neg_lt_zero.mpr hρ, hρ⟩)] with x hx
    rw [← Complex.ofReal_add, hdev.2 (x + ℓ) ⟨by linarith [hx.1], by linarith [hx.2]⟩,
      hdev.2 x ⟨by linarith [hx.1], by linarith [hx.2]⟩, hc x]
  have hfr : ∃ᶠ z : ℂ in 𝓝[≠] 0, G (z + ℓ) = G z := by
    have ht : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[≠] 0) (𝓝[≠] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact fun h => hr (Complex.ofReal_injective (by simpa using h))
    exact ht.frequently (hreal.filter_mono nhdsWithin_le_nhds).frequently
  have hnat₁ : ∀ z ∈ O, s26v_a_IsNatAt q (fun u : ℂ => G (u + ℓ)) z := by
    intro z hz
    have hzr : (z + (ℓ : ℂ)).re ∈ Ioo (0 - ρ) (ℓ + ρ) := by
      rw [Complex.add_re, Complex.ofReal_re]
      exact ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
    have hzi : (z + (ℓ : ℂ)).im ∈ Ioo (-ρ) ρ := by simpa using hz.2
    simpa only [one_mul, add_comm] using
      (s26v_a_natAt_affine (a := (ℓ : ℂ)) (σ := (1 : ℂ)) (u := z) (by simp)
        (by simpa only [one_mul, add_comm] using hdev.1 (z + ℓ) hzr hzi))
  have hnat₂ : ∀ z ∈ O, s26v_a_IsNatAt q G z := by
    intro z hz
    exact hdev.1 z ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩ hz.2
  have hEq := s26v_a_natAt_eqOn hq hOo hOc hnat₁ hnat₂ h0 hfr
  exact fun z hr hi => hEq (show z ∈ O from ⟨hr, hi⟩)

/-- A development over one period extends to a periodic natural-coordinate map on a
horizontal strip about the real axis. -/
theorem exists_periodic_natural_development {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q)
    {c : C(ℝ, X)} (hc : s26v_IsTraj q c) {ℓ : ℝ} (hℓ : 0 < ℓ) (hper : Function.Periodic c ℓ) :
    ∃ ρ > 0, ∃ F : ℂ → X, Function.Periodic F (ℓ : ℂ) ∧ (∀ t : ℝ, F t = c t) ∧
      ∀ z : ℂ, z.im ∈ Ioo (-ρ) ρ → s26v_a_IsNatAt q F z := by
  obtain ⟨r, hr, G, hG⟩ := s26v_a_dev_exists hq (a := 0) (b := ℓ) hℓ.le
    (fun _ _ => Eventually.of_forall hc)
  let ρ := min r (ℓ / 2)
  have hρ : 0 < ρ := lt_min hr (half_pos hℓ)
  have hrρ : ρ ≤ r := min_le_left _ _
  have hℓρ : ρ ≤ ℓ / 2 := min_le_right _ _
  let F : ℂ → X := fun z => G (z - (⌊z.re / ℓ⌋ : ℤ) * ℓ)
  have hFper : Function.Periodic F (ℓ : ℂ) := by
    intro z
    have he : (z + (ℓ : ℂ)).re / ℓ = z.re / ℓ + 1 := by
      rw [Complex.add_re, Complex.ofReal_re, add_div, div_self hℓ.ne']
    dsimp only [F]
    rw [he, Int.floor_add_one, Int.cast_add, Int.cast_one]
    congr 1
    ring
  have hdom (x : ℝ) : x - (⌊x / ℓ⌋ : ℤ) * ℓ ∈ Ico 0 ℓ := by
    have hlo := (le_div_iff₀ hℓ).mp (Int.floor_le (x / ℓ))
    have hhi := (div_lt_iff₀ hℓ).mp (Int.lt_floor_add_one (x / ℓ))
    exact ⟨by linarith, by linarith⟩
  have hreal (t : ℝ) : F t = c t := by
    let n := ⌊t / ℓ⌋
    have ht := hdom t
    have ht' : t - (n : ℝ) * ℓ ∈ Ioo (0 - r) (ℓ + r) :=
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    change G ((t : ℂ) - (n : ℂ) * ℓ) = c t
    rw [← show ((t - (n : ℝ) * ℓ : ℝ) : ℂ) = (t : ℂ) - (n : ℂ) * ℓ by push_cast <;> rfl,
      hG.2 _ ht', hper.sub_int_mul_eq (x := t) n]
  let O : Set ℂ := {z | z.re ∈ Ioo (0 - ρ) (ℓ + ρ) ∧ z.im ∈ Ioo (-ρ) ρ}
  have hOo : IsOpen O := s26v_a_isOpen_rect 0 ℓ ρ
  have hFG : EqOn F G O := by
    intro z hz
    have hzI : z.im ∈ Ioo (-r) r := ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
    by_cases hneg : z.re < 0
    · have hn : ⌊z.re / ℓ⌋ = -1 := Int.floor_eq_iff.2
        ⟨by exact (le_div_iff₀ hℓ).2 (by push_cast; linarith [hz.1.1]),
         by exact (div_lt_iff₀ hℓ).2 (by push_cast; simpa using hneg)⟩
      have hp := periodic_development_eq_on_overlap hq hℓ hr hper hG z
        ⟨by linarith [hz.1.1], hneg.trans hr⟩ hzI
      simpa [F, hn, sub_neg_eq_add] using hp
    · have hnon := le_of_not_gt hneg
      by_cases hlt : z.re < ℓ
      · have hn : ⌊z.re / ℓ⌋ = 0 := Int.floor_eq_zero_iff.2
          ⟨div_nonneg hnon hℓ.le, (div_lt_one hℓ).2 hlt⟩
        simp [F, hn]
      · have hle := le_of_not_gt hlt
        have hn : ⌊z.re / ℓ⌋ = 1 := Int.floor_eq_iff.2
          ⟨(le_div_iff₀ hℓ).2 (by simpa using hle),
           (div_lt_iff₀ hℓ).2 (by push_cast; nlinarith [hz.1.2])⟩
        have hzR : (z - (ℓ : ℂ)).re ∈ Ioo (-r) r := by
          rw [Complex.sub_re, Complex.ofReal_re]
          exact ⟨by linarith, by linarith [hz.1.2]⟩
        have hzI' : (z - (ℓ : ℂ)).im ∈ Ioo (-r) r := by simpa using hzI
        have hp := periodic_development_eq_on_overlap hq hℓ hr hper hG _ hzR hzI'
        rw [sub_add_cancel] at hp
        simpa [F, hn] using hp.symm
  refine ⟨ρ, hρ, F, hFper, hreal, fun z hz => ?_⟩
  let n := ⌊z.re / ℓ⌋
  let u := z - (n : ℂ) * ℓ
  have huRe : u.re ∈ Ico 0 ℓ := by
    simpa [u, n, Complex.sub_re, Complex.mul_re] using hdom z.re
  have huIm : u.im ∈ Ioo (-ρ) ρ := by
    simpa [u, Complex.sub_im, Complex.mul_im] using hz
  have huO : u ∈ O := ⟨⟨by linarith [huRe.1], by linarith [huRe.2]⟩, huIm⟩
  have hnatural : s26v_a_IsNatAt q F u := by
    refine s26v_a_natAt_congr (hG.1 u
      ⟨by linarith [huRe.1], by linarith [huRe.2]⟩
      ⟨by linarith [huIm.1], by linarith [huIm.2]⟩) ?_
    filter_upwards [hOo.mem_nhds huO] with v hv
    exact (hFG hv).symm
  have hnatural' : s26v_a_IsNatAt q (fun v : ℂ => F (v - (n : ℂ) * ℓ)) z := by
    simpa only [one_mul, add_comm, sub_eq_add_neg] using
      (s26v_a_natAt_affine (a := -((n : ℂ) * ℓ)) (σ := (1 : ℂ)) (u := z) (by simp)
        (by simpa only [u, one_mul, add_comm, sub_eq_add_neg] using hnatural))
  exact s26v_a_natAt_congr hnatural'
    (Eventually.of_forall fun v => hFper.sub_int_mul_eq (x := v) n)

/-- A thin enough strip about the real axis has no extra identifications. This uses compactness
of one period and local injectivity of the natural-coordinate map along the central trajectory. -/
theorem exists_thin_periodic_strip {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q)
    {F : ℂ → X} {c : ℝ → X} {ℓ ρ : ℝ} (hℓ : 0 < ℓ) (hρ : 0 < ρ)
    (hper : Function.Periodic F (ℓ : ℂ)) (hreal : ∀ x : ℝ, F x = c x)
    (hinj : ∀ t s : ℝ, c t = c s → ∃ m : ℤ, s = t + m * ℓ)
    (hnat : ∀ z : ℂ, z.im ∈ Ioo (-ρ) ρ → s26v_a_IsNatAt q F z) :
    ∃ ε > 0, ε ≤ ρ ∧ ∀ z z' : ℂ, z.im ∈ Ioo (-ε) ε → z'.im ∈ Ioo (-ε) ε →
      F z = F z' → ∃ m : ℤ, z' = z + m * ℓ := by
  let safe (p : ℂ × ℂ) := F p.1 = F p.2 → ∃ m : ℤ, p.2 = p.1 + m * ℓ
  let U : Set (ℂ × ℂ) := {p | ∀ᶠ p' in 𝓝 p, safe p'}
  let J : Set ℂ := (fun x : ℝ => (x : ℂ)) '' Icc 0 ℓ
  have hJ : IsCompact J := isCompact_Icc.image Complex.continuous_ofReal
  have hU : IsOpen U := isOpen_setOfPred_eventually_nhds
  have hball (a : ℝ) (z : ℂ) (hz : z ∈ Metric.ball (a : ℂ) ρ) :
      z.im ∈ Ioo (-ρ) ρ := by
    have h := Complex.abs_im_le_norm (z - (a : ℂ))
    have hz' : ‖z - (a : ℂ)‖ < ρ := by
      simpa only [Metric.mem_ball, Complex.dist_eq] using hz
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at h
    exact abs_lt.mp (h.trans_lt hz')
  have hKU : J ×ˢ J ⊆ U := by
    rintro ⟨w, w'⟩ ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩
    by_cases he : c a = c b
    · obtain ⟨m, hm⟩ := hinj a b he
      have hmC : (b : ℂ) = (a : ℂ) + m * ℓ := by exact_mod_cast hm
      obtain ⟨r, hr, hI⟩ := s26v_a_natAt_injOn hq hρ (fun z hz => hnat z (hball a z hz))
      change ∀ᶠ p' : ℂ × ℂ in 𝓝 ((a : ℂ), (b : ℂ)), safe p'
      have h1 : ∀ᶠ p' : ℂ × ℂ in 𝓝 ((a : ℂ), (b : ℂ)), p'.1 ∈ Metric.ball (a : ℂ) r :=
        continuous_fst.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hr)
      have h2 : ∀ᶠ p' : ℂ × ℂ in 𝓝 ((a : ℂ), (b : ℂ)),
          p'.2 - (m : ℂ) * ℓ ∈ Metric.ball (a : ℂ) r := by
        have ht : Continuous (fun p' : ℂ × ℂ => p'.2 - (m : ℂ) * ℓ) :=
          continuous_snd.sub continuous_const
        apply ht.continuousAt.preimage_mem_nhds
        change Metric.ball (a : ℂ) r ∈ 𝓝 ((b : ℂ) - m * ℓ)
        rw [hmC, add_sub_cancel_right]
        exact Metric.ball_mem_nhds _ hr
      filter_upwards [h1, h2] with p' hp₁ hp₂ hF
      have hh := hI hp₁ hp₂ (hF.trans (hper.sub_int_mul_eq (x := p'.2) m).symm)
      exact ⟨m, (sub_eq_iff_eq_add).1 hh.symm⟩
    · change ∀ᶠ p' : ℂ × ℂ in 𝓝 ((a : ℂ), (b : ℂ)), safe p'
      have haF := (hnat (a : ℂ) (by simpa using (show (0 : ℝ) ∈ Ioo (-ρ) ρ from
        ⟨neg_lt_zero.mpr hρ, hρ⟩))).1
      have hbF := (hnat (b : ℂ) (by simpa using (show (0 : ℝ) ∈ Ioo (-ρ) ρ from
        ⟨neg_lt_zero.mpr hρ, hρ⟩))).1
      have hp : ContinuousAt (fun p' : ℂ × ℂ => (F p'.1, F p'.2)) ((a : ℂ), (b : ℂ)) :=
        (haF.comp (f := fun p : ℂ × ℂ => p.1) continuous_fst.continuousAt).prodMk
          (hbF.comp (f := fun p : ℂ × ℂ => p.2) continuous_snd.continuousAt)
      have hClosed : IsClosed (diagonal X) := isClosed_diagonal
      have hn : (F (a : ℂ), F (b : ℂ)) ∈ (diagonal X)ᶜ := by
        simpa [mem_diagonal_iff, hreal a, hreal b] using he
      filter_upwards [hp.preimage_mem_nhds (hClosed.isOpen_compl.mem_nhds hn)] with p' hp' hF
      exact (hp' hF).elim
  obtain ⟨d, hd, hK⟩ := (hJ.prod hJ).exists_thickening_subset_open hU hKU
  let ε := min d ρ
  refine ⟨ε, lt_min hd hρ, min_le_right _ _, fun z z' hz hz' hF => ?_⟩
  let n := ⌊z.re / ℓ⌋
  let n' := ⌊z'.re / ℓ⌋
  let a := z - (n : ℂ) * ℓ
  let b := z' - (n' : ℂ) * ℓ
  have hdom (x : ℝ) : x - (⌊x / ℓ⌋ : ℤ) * ℓ ∈ Icc 0 ℓ := by
    have hlo := (le_div_iff₀ hℓ).mp (Int.floor_le (x / ℓ))
    have hhi := (div_lt_iff₀ hℓ).mp (Int.lt_floor_add_one (x / ℓ))
    exact ⟨by linarith, by linarith⟩
  have ha : (a.re : ℂ) ∈ J := ⟨a.re, by simpa [a, n, Complex.sub_re, Complex.mul_re] using hdom z.re, rfl⟩
  have hb : (b.re : ℂ) ∈ J := ⟨b.re, by simpa [b, n', Complex.sub_re, Complex.mul_re] using hdom z'.re, rfl⟩
  have hdist (p : ℂ) (hp : p.im ∈ Ioo (-ε) ε) : dist p (p.re : ℂ) < d := by
    have h := Complex.norm_le_abs_re_add_abs_im (p - (p.re : ℂ))
    rw [Complex.sub_re, Complex.ofReal_re, sub_self, abs_zero, zero_add,
      Complex.sub_im, Complex.ofReal_im, sub_zero] at h
    exact (by simpa only [Complex.dist_eq] using h : dist p (p.re : ℂ) ≤ |p.im|).trans_lt
      ((abs_lt.mpr hp).trans_le (min_le_left _ _))
  have huv : (a, b) ∈ U := hK (Metric.mem_thickening_iff.2
    ⟨((a.re : ℂ), (b.re : ℂ)), ⟨ha, hb⟩, by
      rw [Prod.dist_eq]
      exact max_lt (hdist a (by simpa [a, Complex.sub_im, Complex.mul_im] using hz))
        (hdist b (by simpa [b, Complex.sub_im, Complex.mul_im] using hz'))⟩)
  have hpab : F a = F b := (hper.sub_int_mul_eq (x := z) n).trans (hF.trans (hper.sub_int_mul_eq (x := z') n').symm)
  obtain ⟨m, hm⟩ := (show ∀ᶠ p in 𝓝 (a, b), safe p from huv).self_of_nhds hpab
  refine ⟨m + n' - n, ?_⟩
  change z' - (n' : ℂ) * ℓ = z - (n : ℂ) * ℓ + m * ℓ at hm
  push_cast
  linear_combination hm

/-- A chart natural for the negative differential on an open flat strip is a vertical
cylinder chart for the original differential. -/
theorem isVerticalCylinderChart_of_natAt_neg {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q)
    {F : ℂ → X} {w : ℝ} (hF : ∀ z ∈ flatStrip w, s26v_a_IsNatAt (-q) F z) :
    IsVerticalCylinderChart q F w := by
  have hqv : IsHolQuadDiff (-q) := Submodule.neg_mem _ hq
  have hFo : IsOpen (flatStrip w) :=
    (isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const)
  have hFc : ContinuousOn F (flatStrip w) := fun z hz => (hF z hz).1.continuousWithinAt
  intro z hz
  let W := flatStrip w ∩ F ⁻¹' (chartAt ℂ (F z)).source
  have hWo : IsOpen W := hFc.isOpen_inter_preimage hFo (chartAt ℂ (F z)).open_source
  have hzW : z ∈ W := ⟨hz, mem_chart_source ℂ (F z)⟩
  have hd : DifferentiableOn ℂ (fun u => chartAt ℂ (F z) (F u)) W := fun u hu =>
    (s26v_a_natAt_differentiableAt hqv (hF u hu.1) (F z) hu.2).differentiableWithinAt
  refine ⟨(hF z hz).1, hd.analyticOnNhd hWo z hzW, ?_⟩
  filter_upwards [hWo.mem_nhds hzW] with u hu
  obtain ⟨v, hv, hvq⟩ := s26v_a_natAt_chart hqv (hF u hu.1) (F z) hu.2
  rw [hv.deriv]
  simpa only [Pi.neg_apply, neg_mul, neg_neg] using congrArg Neg.neg hvq

/-- Natural coordinates of a flat cylinder centred on a specified trajectory, allowing
different widths on the two sides of the central leaf. -/
structure CenteredCylinder (q : X → ℂ → ℂ) (c : ℝ → X) (ℓ : ℝ) where
  leftWidth : ℝ
  rightWidth : ℝ
  left_pos : 0 < leftWidth
  right_pos : 0 < rightWidth
  F : ℂ → X
  natural : ∀ z : ℂ, z.im ∈ Ioo (-leftWidth) rightWidth → s26v_a_IsNatAt q F z
  central : ∀ t : ℝ, F t = c t
  periodic : Function.Periodic F (ℓ : ℂ)
  injective_mod_period : ∀ z z' : ℂ, z.im ∈ Ioo (-leftWidth) rightWidth →
    z'.im ∈ Ioo (-leftWidth) rightWidth → F z = F z' → ∃ n : ℤ, z' = z + n * ℓ

/-- Put the lower edge of a centred cylinder at imaginary coordinate zero. -/
def CenteredCylinder.toFlatCylChart {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q)
    {c : ℝ → X} {ℓ : ℝ} (hℓ : 0 < ℓ) (B : CenteredCylinder (-q) c ℓ) : FlatCylChart q := by
  let a := B.leftWidth
  let b := B.rightWidth
  let G : ℂ → X := fun z => B.F (z - (a : ℂ) * Complex.I)
  have hshift (z : ℂ) (hz : z ∈ flatStrip (a + b)) :
      (z - (a : ℂ) * Complex.I).im ∈ Ioo (-a) b := by
    have hz' : 0 < z.im ∧ z.im < a + b := hz
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im,
      Complex.I_re, mul_one, mul_zero, add_zero]
    exact ⟨by linarith [hz'.1], by linarith [hz'.2]⟩
  have hGnat (z : ℂ) (hz : z ∈ flatStrip (a + b)) : s26v_a_IsNatAt (-q) G z := by
    simpa only [G, one_mul, add_comm, sub_eq_add_neg] using
      (s26v_a_natAt_affine (a := -((a : ℂ) * Complex.I)) (σ := (1 : ℂ)) (u := z) (by simp)
        (by simpa only [one_mul, add_comm, sub_eq_add_neg] using B.natural _ (hshift z hz)))
  have hGper (z : ℂ) (_hz : z ∈ flatStrip (a + b)) : G (z + ℓ) = G z := by
    dsimp [G]
    rw [show z + (ℓ : ℂ) - a * Complex.I = (z - a * Complex.I) + ℓ by ring, B.periodic _]
  have hGinj (z : ℂ) (hz : z ∈ flatStrip (a + b)) (z' : ℂ) (hz' : z' ∈ flatStrip (a + b))
      (he : G z = G z') : ∃ m : ℤ, z' = z + m * ℓ := by
    obtain ⟨m, hm⟩ := B.injective_mod_period (z - a * Complex.I) (z' - a * Complex.I)
      (hshift z hz) (hshift z' hz') he
    exact ⟨m, by linear_combination hm⟩
  exact ⟨G, a + b, ℓ, add_pos B.left_pos B.right_pos, hℓ, hGper, hGinj,
    isVerticalCylinderChart_of_natAt_neg hq hGnat⟩

/-- Every periodic trajectory admits a symmetric centred flat cylinder of positive width,
using its primitive flat period. -/
theorem exists_symmetric_centeredCylinder {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q)
    {c : C(ℝ, X)} (hc : s26v_IsTraj q c) {d : ℝ} (hd : d ≠ 0)
    (hper : Function.Periodic c d) :
    ∃ ℓ > 0, ∃ B : CenteredCylinder q c ℓ, B.leftWidth = B.rightWidth := by
  obtain ⟨ℓ, hℓ, hperℓ, hinjℓ⟩ := exists_primitive_period_of_traj hq hc hd hper
  obtain ⟨ρ, hρ, F, hFper, hreal, hnat⟩ := exists_periodic_natural_development hq hc hℓ hperℓ
  obtain ⟨ε, hε, hερ, hinj⟩ := exists_thin_periodic_strip hq hℓ hρ hFper hreal hinjℓ hnat
  exact ⟨ℓ, hℓ, ⟨ε, ε, hε, hε, F, fun z hz => hnat z
    ⟨(neg_le_neg hερ).trans_lt hz.1, hz.2.trans_le hερ⟩, hreal, hFper, hinj⟩, rfl⟩

/-- A periodic vertical trajectory lies on the central leaf of an embedded flat cylinder. -/
theorem exists_vertical_cylinder_of_periodic_traj {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q)
    {c : C(ℝ, X)} (hc : s26v_IsTraj (-q) c) {d : ℝ}
    (hd : d ≠ 0) (hper : Function.Periodic c d) :
    ∃ D : FlatCylChart q, ∀ t : ℝ, D.F ((t : ℂ) + (D.w / 2 : ℝ) * Complex.I) = c t := by
  have hqv : IsHolQuadDiff (-q) := Submodule.neg_mem _ hq
  obtain ⟨ℓ, hℓ, B, hB⟩ := exists_symmetric_centeredCylinder hqv hc hd hper
  refine ⟨B.toFlatCylChart hq hℓ, fun t => ?_⟩
  change B.F ((t : ℂ) + (((B.leftWidth + B.rightWidth) / 2 : ℝ) : ℂ) * Complex.I -
    B.leftWidth * Complex.I) = c t
  rw [show (B.leftWidth + B.rightWidth) / 2 = B.leftWidth by linarith, add_sub_cancel_right,
    B.central t]

end Thurston
