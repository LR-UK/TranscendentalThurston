module

public import Thurston.Analysis.WeightedLength
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Thurston.Analysis.LoopCompactness

@[expose] public section

/-! # Upper bounds for weighted length (Q0002 step L4(a))

The circle comparison bounds the background weighted length of an inverse-marked testing circle by
its pulled-back density integral. The abstract step: if every weighted chord over `[s, t]` is at
most `∫_{(s,t]} g`, then the weighted length is at most `∫_{[a,b]} g`. Partition intervals
`(u_i, u_{i+1}]` are disjoint.

* `wLength_le_lintegral`.
-/

open Set MeasureTheory Function
open scoped ENNReal

noncomputable section

namespace Thurston

variable {α : Type*} [PseudoMetricSpace α]

/-- **Weighted length from local chord bounds.** -/
theorem wLength_le_lintegral {a b : ℝ} [Fact (a ≤ b)] (w : α → ℝ≥0∞) (γ : C(Icc a b, α))
    {g : ℝ → ℝ≥0∞}
    (h : ∀ s t : Icc a b, s ≤ t → wTerm w s t (Icc s t) γ ≤ ∫⁻ r in Ioc (s : ℝ) t, g r) :
    wLength w γ ≤ ∫⁻ r in Icc a b, g r := by
  refine iSup_le fun n => iSup_le fun u => ?_
  set I : Fin n → Set ℝ := fun i => Ioc (u.1 i.castSucc : ℝ) (u.1 i.succ) with hI
  have hdisj : Pairwise (Disjoint on I) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm ((lt_or_gt_of_ne hij).resolve_left hlt)).symm
    refine Set.disjoint_left.2 fun r hri hrj => ?_
    have h1 : (u.1 i.succ : ℝ) ≤ u.1 j.castSucc :=
      u.2 (Fin.succ_le_castSucc_iff.2 hlt)
    exact absurd (hri.2.trans h1) (not_le.2 hrj.1)
  calc ∑ i : Fin n, wTerm w (u.1 i.castSucc) (u.1 i.succ) (Icc (u.1 i.castSucc) (u.1 i.succ)) γ
      ≤ ∑ i : Fin n, ∫⁻ r in I i, g r :=
        Finset.sum_le_sum fun i _ => h _ _ (u.2 (Fin.castSucc_le_succ i))
    _ = ∫⁻ r in ⋃ i, I i, g r := by
        rw [lintegral_iUnion (fun i => measurableSet_Ioc) hdisj, tsum_fintype]
    _ ≤ ∫⁻ r in Icc a b, g r := by
        refine lintegral_mono_set (iUnion_subset fun i => ?_)
        exact Ioc_subset_Icc_self.trans (Icc_subset_Icc (u.1 i.castSucc).2.1 (u.1 i.succ).2.2)


/-- Splitting a weighted chord along a monotone sequence. -/
theorem wTerm_le_sum {K : Type*} [TopologicalSpace K] [LinearOrder K] [CompactIccSpace K]
    (w : α → ℝ≥0∞) (γ : C(K, α)) {v : ℕ → K} (hv : Monotone v) (N : ℕ) :
    wTerm w (v 0) (v N) (Icc (v 0) (v N)) γ ≤
      ∑ k ∈ Finset.range N, wTerm w (v k) (v (k + 1)) (Icc (v k) (v (k + 1))) γ := by
  induction N with
  | zero => simp [wTerm]
  | succ N ih =>
    rw [Finset.sum_range_succ]
    exact (wTerm_le_split w γ (hv (Nat.zero_le N)) (hv N.le_succ)).trans (add_le_add ih le_rfl)

/-- **Weighted length from short chord bounds.** It suffices to bound the chords over parameter
intervals of length `< δ`; longer chords are split uniformly. -/
theorem wLength_le_lintegral_of_local {a b : ℝ} [Fact (a ≤ b)] (w : α → ℝ≥0∞)
    (γ : C(Icc a b, α)) {g : ℝ → ℝ≥0∞} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ s t : Icc a b, s ≤ t → (t : ℝ) - s < δ →
      wTerm w s t (Icc s t) γ ≤ ∫⁻ r in Ioc (s : ℝ) t, g r) :
    wLength w γ ≤ ∫⁻ r in Icc a b, g r := by
  have hab : a ≤ b := Fact.out
  refine wLength_le_lintegral w γ fun s t hst => ?_
  have hst' : (s : ℝ) ≤ t := hst
  obtain ⟨N, hN⟩ := exists_nat_gt (((t : ℝ) - s) / δ)
  set N' : ℕ := N + 1 with hN'
  have hN'pos : (0 : ℝ) < N' := by positivity
  set hh : ℝ := ((t : ℝ) - s) / N' with hhh
  have hh0 : 0 ≤ hh := div_nonneg (by linarith) hN'pos.le
  have hhδ : hh < δ := by
    rw [hhh, div_lt_iff₀ hN'pos]
    have := (div_lt_iff₀ hδ).1 hN
    push_cast [hN']
    nlinarith
  set v : ℕ → Icc a b := fun k => projIcc a b hab ((s : ℝ) + k * hh) with hv
  have hvmono : Monotone v := fun i j hij =>
    monotone_projIcc hab (by gcongr)
  have hval : ∀ k ≤ N', ((v k : Icc a b) : ℝ) = s + k * hh := by
    intro k hk
    have hle : (s : ℝ) + k * hh ≤ t := by
      have : (k : ℝ) * hh ≤ N' * hh := by gcongr
      have hNh : (N' : ℝ) * hh = t - s := by rw [hhh]; field_simp
      linarith
    show ((projIcc a b hab ((s : ℝ) + k * hh) : Icc a b) : ℝ) = _
    rw [projIcc_of_mem hab ⟨by nlinarith [s.2.1, hh0], hle.trans t.2.2⟩]
  have hv0 : v 0 = s := Subtype.ext (by rw [hval 0 (Nat.zero_le _)]; simp)
  have hvN : v N' = t := Subtype.ext (by
    rw [hval N' le_rfl, hhh]; field_simp; ring)
  have hdisj : Pairwise (Disjoint on fun k : Fin N' => Ioc ((v k : ℝ)) (v (k + 1))) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm ((lt_or_gt_of_ne hij).resolve_left hlt)).symm
    refine Set.disjoint_left.2 fun r hri hrj => ?_
    have h1 : ((v ((i : ℕ) + 1) : Icc a b) : ℝ) ≤ v (j : ℕ) := hvmono (Nat.succ_le_of_lt hlt)
    exact absurd (hri.2.trans h1) (not_le.2 hrj.1)
  calc wTerm w s t (Icc s t) γ
      = wTerm w (v 0) (v N') (Icc (v 0) (v N')) γ := by rw [hv0, hvN]
    _ ≤ ∑ k ∈ Finset.range N', wTerm w (v k) (v (k + 1)) (Icc (v k) (v (k + 1))) γ :=
        wTerm_le_sum w γ hvmono N'
    _ ≤ ∑ k ∈ Finset.range N', ∫⁻ r in Ioc ((v k : ℝ)) (v (k + 1)), g r := by
        refine Finset.sum_le_sum fun k hk => h _ _ (hvmono k.le_succ) ?_
        have hk' := Finset.mem_range.1 hk
        rw [hval (k + 1) hk', hval k hk'.le]
        push_cast
        linarith
    _ = ∑ k : Fin N', ∫⁻ r in Ioc ((v k : ℝ)) (v (k + 1)), g r :=
        (Fin.sum_univ_eq_sum_range (fun k => ∫⁻ r in Ioc ((v k : ℝ)) (v (k + 1)), g r) N').symm
    _ = ∫⁻ r in ⋃ k : Fin N', Ioc ((v k : ℝ)) (v (k + 1)), g r := by
        rw [lintegral_iUnion (fun k => measurableSet_Ioc) hdisj, tsum_fintype]
    _ ≤ ∫⁻ r in Ioc (s : ℝ) t, g r := by
        refine lintegral_mono_set (iUnion_subset fun k => Ioc_subset_Ioc ?_ ?_)
        · rw [← hv0]; exact hvmono (Nat.zero_le _)
        · rw [← hvN]; exact hvmono (Nat.succ_le_of_lt k.2)

/-- **Weighted length bounds pass to uniform limits** (step L6): for a lower semicontinuous weight,
the sublevel sets of `wLength w` are closed in `C(K, α)`. -/
theorem wLength_le_of_tendsto {K : Type*} [TopologicalSpace K] [LinearOrder K] [CompactIccSpace K]
    {w : α → ℝ≥0∞} (hw : LowerSemicontinuous w) {ι : Type*} {l : Filter ι} [l.NeBot]
    {γs : ι → C(K, α)} {γ : C(K, α)} (hlim : Filter.Tendsto γs l (nhds γ)) {L : ℝ≥0∞}
    (hL : ∀ᶠ i in l, wLength w (γs i) ≤ L) : wLength w γ ≤ L :=
  ((lowerSemicontinuous_wLength hw).isClosed_preimage L).mem_of_tendsto hlim hL

/-- **Weighted length under monotone surjective reparametrisation** (step L6(b)): if `φ` is monotone
and surjective, then `wLength w g ≤ wLength w (g ∘ φ)`. Partitions of the domain of `g` lift through
a section of `φ`, which is monotone on them. -/
theorem wLength_le_comp {K K' : Type*} [TopologicalSpace K] [LinearOrder K] [CompactIccSpace K]
    [TopologicalSpace K'] [LinearOrder K'] [CompactIccSpace K'] (w : α → ℝ≥0∞) (φ : C(K, K'))
    (hφm : Monotone φ) (hφs : Function.Surjective φ) (g : C(K', α)) :
    wLength w g ≤ wLength w (g.comp φ) := by
  refine iSup_le fun n => iSup_le fun v => ?_
  set σ := Function.surjInv hφs with hσ
  have hσφ : ∀ y, φ (σ y) = y := Function.surjInv_eq hφs
  have hum : Monotone (σ ∘ v.1) := by
    intro i j hij
    rcases (v.2 hij).lt_or_eq with hlt | heq
    · by_contra hcon
      push Not at hcon
      have := hφm hcon.le
      simp only [Function.comp, hσφ] at this
      exact absurd hlt (not_lt.2 this)
    · simp [Function.comp, heq]
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (le_iSup_of_le n (le_iSup_of_le ⟨_, hum⟩ le_rfl))
  unfold wTerm
  simp only [ContinuousMap.comp_apply, Function.comp, hσφ]
  gcongr
  refine le_iInf₂ fun s hs => iInf₂_le (φ s) ⟨?_, ?_⟩
  · have := hφm hs.1; rwa [hσφ] at this
  · have := hφm hs.2; rwa [hσφ] at this

/-- **Lipschitz representatives with no larger weighted length** (step L6(b)). A path on `[0,1]` of
variation at most `L` has an `L`-Lipschitz reparametrisation `g'` with
`wLength w g' ≤ wLength w g` (`exists_lipschitz_reparam`, `wLength_le_comp`). -/
theorem exists_lipschitz_wLength_le {Y : Type*} [MetricSpace Y] (w : Y → ℝ≥0∞)
    (g : C(Icc (0 : ℝ) 1, Y)) {L : ℝ} (hL : 0 ≤ L)
    (hV : eVariationOn (fun s => g (projIcc 0 1 zero_le_one s)) (Icc 0 1) ≤ ENNReal.ofReal L) :
    ∃ g' : C(Icc (0 : ℝ) 1, Y), LipschitzWith (Real.toNNReal L) g' ∧
      wLength w g' ≤ wLength w g := by
  have hgc : ContinuousOn (fun s => g (projIcc 0 1 zero_le_one s)) (Icc 0 1) :=
    (g.continuous.comp continuous_projIcc).continuousOn
  obtain ⟨g'', hlip, φ, hφc, hφm, hφmaps, hφs, hφeq⟩ := exists_lipschitz_reparam hgc hL hV
  set G : C(Icc (0 : ℝ) 1, Y) := ⟨fun s => g'' s, hlip.continuousOn.domRestrict⟩ with hG
  have hGlip : LipschitzWith (Real.toNNReal L) G := hlip.to_restrict
  set Φ : C(Icc (0 : ℝ) 1, Icc (0 : ℝ) 1) :=
    ⟨fun s => ⟨φ s, hφmaps s.2⟩, (hφc.domRestrict).subtype_mk _⟩ with hΦ
  have hΦm : Monotone Φ := fun a b hab => hφm a.2 b.2 hab
  have hΦs : Function.Surjective Φ := fun y => by
    obtain ⟨s, hs, hsy⟩ := hφs y.2
    exact ⟨⟨s, hs⟩, Subtype.ext hsy⟩
  have hcomp : G.comp Φ = g := by
    ext s
    have := hφeq s s.2
    simp only [projIcc_val] at this
    exact this.symm
  refine ⟨G, hGlip, ?_⟩
  have := wLength_le_comp w Φ hΦm hΦs G
  rwa [hcomp] at this

/-- **Lipschitz reparametrisation, with the reparametrisation** (containment and homotopy of the
original circles in cases (f), (g)): as `exists_lipschitz_wLength_le`, and `g = g' ∘ Φ` for a
continuous monotone surjection `Φ` of `[0, 1]`, so `g` and `g'` have the same image. -/
theorem exists_lipschitz_wLength_le_comp {Y : Type*} [MetricSpace Y] (w : Y → ℝ≥0∞)
    (g : C(Icc (0 : ℝ) 1, Y)) {L : ℝ} (hL : 0 ≤ L)
    (hV : eVariationOn (fun s => g (projIcc 0 1 zero_le_one s)) (Icc 0 1) ≤ ENNReal.ofReal L) :
    ∃ g' : C(Icc (0 : ℝ) 1, Y), LipschitzWith (Real.toNNReal L) g' ∧
      wLength w g' ≤ wLength w g ∧ ∃ Φ : C(Icc (0 : ℝ) 1, Icc (0 : ℝ) 1), Monotone Φ ∧
        Function.Surjective Φ ∧ g'.comp Φ = g := by
  have hgc : ContinuousOn (fun s => g (projIcc 0 1 zero_le_one s)) (Icc 0 1) :=
    (g.continuous.comp continuous_projIcc).continuousOn
  obtain ⟨g'', hlip, φ, hφc, hφm, hφmaps, hφs, hφeq⟩ := exists_lipschitz_reparam hgc hL hV
  set G : C(Icc (0 : ℝ) 1, Y) := ⟨fun s => g'' s, hlip.continuousOn.domRestrict⟩ with hG
  have hGlip : LipschitzWith (Real.toNNReal L) G := hlip.to_restrict
  set Φ : C(Icc (0 : ℝ) 1, Icc (0 : ℝ) 1) :=
    ⟨fun s => ⟨φ s, hφmaps s.2⟩, (hφc.domRestrict).subtype_mk _⟩ with hΦ
  have hΦm : Monotone Φ := fun a b hab => hφm a.2 b.2 hab
  have hΦs : Function.Surjective Φ := fun y => by
    obtain ⟨s, hs, hsy⟩ := hφs y.2
    exact ⟨⟨s, hs⟩, Subtype.ext hsy⟩
  have hcomp : G.comp Φ = g := by
    ext s
    have := hφeq s s.2
    simp only [projIcc_val] at this
    exact this.symm
  refine ⟨G, hGlip, ?_, Φ, hΦm, hΦs, hcomp⟩
  have := wLength_le_comp w Φ hΦm hΦs G
  rwa [hcomp] at this
end Thurston
