module

public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Order.Interval.Set.ProjIcc

@[expose] public section

/-! # Weighted length and its lower semicontinuity (Stage 5.2, step 2)

The short-circle argument of `prop:cylinder-asymptotic` uses the following: for uniformly
convergent paths, weighted length is lower semicontinuous whenever the weight is nonnegative and
lower semicontinuous.

For a path `γ ∈ C(K, α)` in a pseudometric space and a weight `w : α → [0, ∞]`, set

  `wLength w γ = sup over monotone partitions u₀ ≤ u₁ ≤ ⋯ ≤ uₙ of K of
    ∑ᵢ (inf_{s ∈ [uᵢ, uᵢ₊₁]} w(γ s)) · edist (γ uᵢ) (γ uᵢ₊₁)`.

With `w ≡ 1` this is at most the variation (`eVariationOn`). For continuous `w` and rectifiable
`γ` it is the length integral `∫ w(γ) |dγ|`. The comparison with chart integrals is supplied when
the density is applied.

**Theorem** (`lowerSemicontinuous_wLength`). If `w` is lower semicontinuous, then `wLength w` is
lower semicontinuous on `C(K, α)` with the compact-open topology, which for compact `K` is the
topology of uniform convergence.

**Proof.**
- Each `inf_{[u,v]} w ∘ γ` is lower semicontinuous in `γ`: the superlevel sets of `w` are open,
  and `{γ | γ([u, v]) ⊆ U}` is open.
- Each `edist (γ u) (γ v)` is continuous.
- A lower semicontinuous term times a continuous finite one is lower semicontinuous (`lsc_mul`).
- Finite sums and suprema preserve lower semicontinuity (Mathlib).
-/

open Set Filter Topology
open scoped ENNReal

noncomputable section

namespace Thurston

variable {X : Type*} [TopologicalSpace X]

/-- A lower semicontinuous factor times a continuous finite factor is lower semicontinuous. -/
theorem lsc_mul {m d : X → ℝ≥0∞} (hm : LowerSemicontinuous m) (hd : Continuous d)
    (hdt : ∀ x, d x ≠ ⊤) : LowerSemicontinuous fun x => m x * d x := by
  intro x₀ b hb
  replace hb : b < m x₀ * d x₀ := hb
  have hm0 : m x₀ ≠ 0 := by rintro h; rw [h, zero_mul] at hb; exact not_lt_zero hb
  -- an `m' < m x₀` with `b < m' * d x₀`
  have hU : {m' : ℝ≥0∞ | b < m' * d x₀} ∈ 𝓝 (m x₀) :=
    (ENNReal.continuous_mul_const (hdt x₀)).isOpen_preimage _ isOpen_Ioi |>.mem_nhds hb
  obtain ⟨l, hl, hsub⟩ := exists_Ioc_subset_of_mem_nhds hU ⟨0, pos_iff_ne_zero.2 hm0⟩
  obtain ⟨m', hm'l, hm'⟩ := exists_between hl
  have hbm' : b < m' * d x₀ := hsub ⟨hm'l, hm'.le⟩
  have hm't : m' ≠ ⊤ := ne_top_of_lt hm'
  filter_upwards [hm x₀ m' hm', (ENNReal.continuous_const_mul hm't).continuousAt.comp
    hd.continuousAt |>.eventually (lt_mem_nhds hbm')] with x h1 h2
  exact h2.trans_le (mul_le_mul_left h1.le _)

variable {K : Type*} [TopologicalSpace K] {α : Type*} [PseudoMetricSpace α]

/-- The infimum of a lower semicontinuous weight over the image of a compact set. -/
theorem lowerSemicontinuous_iInf_comp {w : α → ℝ≥0∞} (hw : LowerSemicontinuous w) {C : Set K}
    (hC : IsCompact C) : LowerSemicontinuous fun γ : C(K, α) => ⨅ s ∈ C, w (γ s) := by
  intro γ₀ b hb
  obtain ⟨b', hbb', hb'⟩ := exists_between hb
  have hU : IsOpen {y : α | b' < w y} := hw.isOpen_preimage b'
  have hmaps : MapsTo γ₀ C {y | b' < w y} := fun s hs =>
    hb'.trans_le (iInf₂_le s hs)
  filter_upwards [(ContinuousMap.isOpen_setOfPred_mapsTo hC hU).mem_nhds hmaps] with γ hγ
  refine hbb'.trans_le (le_iInf₂ fun s hs => (hγ hs).le)

/-- One term of a partition sum. -/
def wTerm (w : α → ℝ≥0∞) (u v : K) (C : Set K) (γ : C(K, α)) : ℝ≥0∞ :=
  (⨅ s ∈ C, w (γ s)) * edist (γ u) (γ v)

theorem lowerSemicontinuous_wTerm {w : α → ℝ≥0∞} (hw : LowerSemicontinuous w) (u v : K)
    {C : Set K} (hC : IsCompact C) :
    LowerSemicontinuous (wTerm w u v C) :=
  lsc_mul (lowerSemicontinuous_iInf_comp hw hC)
    ((continuous_eval_const u).edist (continuous_eval_const v))
    fun γ => edist_ne_top _ _

section Ordered

variable [LinearOrder K] [CompactIccSpace K]

/-- **Weighted length**: the supremum over monotone partitions `u₀ ≤ ⋯ ≤ uₙ` of
`∑ (inf_{[uᵢ, uᵢ₊₁]} w ∘ γ) · edist (γ uᵢ) (γ uᵢ₊₁)`. -/
def wLength (w : α → ℝ≥0∞) (γ : C(K, α)) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (u : {u : Fin (n + 1) → K // Monotone u}),
    ∑ i : Fin n, wTerm w (u.1 i.castSucc) (u.1 i.succ) (Icc (u.1 i.castSucc) (u.1 i.succ)) γ

/-- **Lower semicontinuity of weighted length under uniform convergence.** -/
theorem lowerSemicontinuous_wLength {w : α → ℝ≥0∞} (hw : LowerSemicontinuous w) :
    LowerSemicontinuous (wLength (K := K) w) :=
  lowerSemicontinuous_iSup fun n => lowerSemicontinuous_iSup fun u =>
    lowerSemicontinuous_sum fun i _ => lowerSemicontinuous_wTerm hw _ _ isCompact_Icc

/-- Weighted length is monotone in the weight. -/
theorem wLength_mono {w w' : α → ℝ≥0∞} (h : ∀ y, w y ≤ w' y) (γ : C(K, α)) :
    wLength w γ ≤ wLength w' γ :=
  iSup_mono fun n => iSup_mono fun u => Finset.sum_le_sum fun i _ => by
    unfold wTerm; gcongr; exact h _

/-- **Refinement increases partition terms** (Q0002 step L5(a)): splitting `[s, t]` at `m` does not
decrease the weighted chord sum, since the infimum over a smaller interval is larger and the chord
satisfies the triangle inequality. -/
theorem wTerm_le_split (w : α → ℝ≥0∞) (γ : C(K, α)) {s m t : K} (hsm : s ≤ m) (hmt : m ≤ t) :
    wTerm w s t (Icc s t) γ ≤ wTerm w s m (Icc s m) γ + wTerm w m t (Icc m t) γ := by
  unfold wTerm
  have h1 : (⨅ r ∈ Icc s t, w (γ r)) ≤ ⨅ r ∈ Icc s m, w (γ r) :=
    iInf₂_mono' fun r hr => ⟨r, Icc_subset_Icc_right hmt hr, le_rfl⟩
  have h2 : (⨅ r ∈ Icc s t, w (γ r)) ≤ ⨅ r ∈ Icc m t, w (γ r) :=
    iInf₂_mono' fun r hr => ⟨r, Icc_subset_Icc_left hsm hr, le_rfl⟩
  calc (⨅ r ∈ Icc s t, w (γ r)) * edist (γ s) (γ t)
      ≤ (⨅ r ∈ Icc s t, w (γ r)) * (edist (γ s) (γ m) + edist (γ m) (γ t)) := by
        gcongr; exact edist_triangle _ _ _
    _ = (⨅ r ∈ Icc s t, w (γ r)) * edist (γ s) (γ m) +
          (⨅ r ∈ Icc s t, w (γ r)) * edist (γ m) (γ t) := mul_add _ _ _
    _ ≤ (⨅ r ∈ Icc s m, w (γ r)) * edist (γ s) (γ m) +
          (⨅ r ∈ Icc m t, w (γ r)) * edist (γ m) (γ t) := by gcongr

end Ordered

/-! ### Weighted variation on sets (Q0002 step L5(b))

A set version of weighted length for paths `γ : ℝ → α`, in the style of Mathlib's `eVariationOn`.
It is superadditive over adjacent sets (`wVarOn_add_le_union`, copied from
`eVariationOn.add_le_union`). On an order-connected set it dominates
`(inf w ∘ γ) · eVariationOn γ` (`inf_mul_eVariationOn_le_wVarOn`). With Tau Ceti's
`eVariationOn_eq_pathELength`, this bounds the cost of trajectory pieces, which can then be summed.
-/

section Variation

/-- One weighted chord term along a sequence `z`. -/
def wChord (w : α → ℝ≥0∞) (γ : ℝ → α) (z : ℕ → ℝ) (i : ℕ) : ℝ≥0∞ :=
  (⨅ r ∈ Icc (z i) (z (i + 1)), w (γ r)) * edist (γ (z (i + 1))) (γ (z i))

/-- **Weighted variation** of `γ` on `s`: the supremum over monotone sequences in `s` of the
weighted chord sums. -/
def wVarOn (w : α → ℝ≥0∞) (γ : ℝ → α) (s : Set ℝ) : ℝ≥0∞ :=
  ⨆ p : ℕ × {z : ℕ → ℝ // Monotone z ∧ ∀ i, z i ∈ s}, ∑ i ∈ Finset.range p.1, wChord w γ p.2.1 i

theorem sum_le_wVarOn (w : α → ℝ≥0∞) (γ : ℝ → α) {s : Set ℝ} {z : ℕ → ℝ} (hz : Monotone z)
    (zs : ∀ i, z i ∈ s) (n : ℕ) : ∑ i ∈ Finset.range n, wChord w γ z i ≤ wVarOn w γ s :=
  le_iSup_of_le (⟨n, z, hz, zs⟩ : ℕ × {z : ℕ → ℝ // Monotone z ∧ ∀ i, z i ∈ s}) le_rfl

/-- **Superadditivity** over a set `s` lying to the left of `t`. -/
theorem wVarOn_add_le_union (w : α → ℝ≥0∞) (γ : ℝ → α) {s t : Set ℝ}
    (h : ∀ x ∈ s, ∀ y ∈ t, x ≤ y) : wVarOn w γ s + wVarOn w γ t ≤ wVarOn w γ (s ∪ t) := by
  have hempty : wVarOn w γ ∅ = 0 :=
    le_antisymm (iSup_le fun p => absurd (p.2.2.2 0) (notMem_empty _)) bot_le
  by_cases hs : s = ∅
  · rw [hs, hempty, zero_add, empty_union]
  have : Nonempty {z : ℕ → ℝ // Monotone z ∧ ∀ i, z i ∈ s} :=
    eVariationOn.nonempty_monotone_mem (nonempty_iff_ne_empty.2 hs)
  by_cases ht : t = ∅
  · rw [ht, hempty, add_zero, union_empty]
  have : Nonempty {z : ℕ → ℝ // Monotone z ∧ ∀ i, z i ∈ t} :=
    eVariationOn.nonempty_monotone_mem (nonempty_iff_ne_empty.2 ht)
  refine ENNReal.iSup_add_iSup_le ?_
  rintro ⟨n, ⟨u, hu, us⟩⟩ ⟨m, ⟨v, hv, vt⟩⟩
  let z : ℕ → ℝ := fun i => if i ≤ n then u i else v (i - (n + 1))
  have hz : Monotone z := by
    intro i j hij
    simp only [z]
    split_ifs with h1 h2 h2
    · exact hu hij
    · exact h _ (us i) _ (vt _)
    · omega
    · exact hv (by omega)
  have zst : ∀ i, z i ∈ s ∪ t := fun i => by
    simp only [z]; split_ifs
    · exact Or.inl (us i)
    · exact Or.inr (vt _)
  have h1 : ∑ i ∈ Finset.range n, wChord w γ u i = ∑ i ∈ Finset.range n, wChord w γ z i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    simp only [wChord, z, show i ≤ n by omega, show i + 1 ≤ n by omega, ite_true]
  have h2 : ∑ i ∈ Finset.range m, wChord w γ v i =
      ∑ i ∈ Finset.range m, wChord w γ z (n + 1 + i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [wChord, z, show ¬ n + 1 + i ≤ n by omega, show ¬ n + 1 + i + 1 ≤ n by omega,
      ite_false]
    rw [show n + 1 + i - (n + 1) = i by omega, show n + 1 + i + 1 - (n + 1) = i + 1 by omega]
  calc (∑ i ∈ Finset.range n, wChord w γ u i) + ∑ i ∈ Finset.range m, wChord w γ v i
      = (∑ i ∈ Finset.range n, wChord w γ z i) +
          ∑ i ∈ Finset.Ico (n + 1) (n + 1 + m), wChord w γ z i := by
        rw [h1, h2, Finset.sum_Ico_eq_sum_range, show n + 1 + m - (n + 1) = m by omega]
    _ ≤ ∑ i ∈ Finset.range (n + 1 + m), wChord w γ z i := by
        rw [← Finset.sum_union]
        · refine Finset.sum_le_sum_of_subset fun i hi => ?_
          rcases Finset.mem_union.1 hi with h | h
          · exact Finset.mem_range.2 (by have := Finset.mem_range.1 h; omega)
          · exact Finset.mem_range.2 (by have := Finset.mem_Ico.1 h; omega)
        · exact Finset.disjoint_left.2 fun i h1 h2 => by
            have := Finset.mem_range.1 h1; have := Finset.mem_Ico.1 h2; omega
    _ ≤ wVarOn w γ (s ∪ t) := sum_le_wVarOn w γ hz zst _

/-- **Weighted variation dominates the infimum of the weight times the variation** on an
order-connected set. -/
theorem inf_mul_eVariationOn_le_wVarOn (w : α → ℝ≥0∞) (γ : ℝ → α) {s : Set ℝ}
    (hs : s.OrdConnected) : (⨅ r ∈ s, w (γ r)) * eVariationOn γ s ≤ wVarOn w γ s := by
  unfold eVariationOn
  rw [ENNReal.mul_iSup]
  refine iSup_le fun p => ?_
  rw [Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (sum_le_wVarOn w γ p.2.2.1 p.2.2.2 p.1)
  unfold wChord
  have hinf : (⨅ r ∈ s, w (γ r)) ≤ ⨅ r ∈ Icc (p.2.1 i) (p.2.1 (i + 1)), w (γ r) :=
    le_iInf₂ fun r hr => iInf₂_le r (hs.out (p.2.2.2 i) (p.2.2.2 (i + 1)) hr)
  exact mul_le_mul_left hinf _

/-- Weighted variation is monotone in the set. -/
theorem wVarOn_mono (w : α → ℝ≥0∞) (γ : ℝ → α) {s t : Set ℝ} (hst : s ⊆ t) :
    wVarOn w γ s ≤ wVarOn w γ t :=
  iSup_le fun p => sum_le_wVarOn w γ p.2.2.1 (fun i => hst (p.2.2.2 i)) p.1

/-- **Finite superadditivity** along a monotone sequence of break points. -/
theorem sum_wVarOn_Icc_le (w : α → ℝ≥0∞) (γ : ℝ → α) {t : ℕ → ℝ} (ht : Monotone t) (n : ℕ) :
    ∑ k ∈ Finset.range n, wVarOn w γ (Icc (t k) (t (k + 1))) ≤ wVarOn w γ (Icc (t 0) (t n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    calc (∑ k ∈ Finset.range n, wVarOn w γ (Icc (t k) (t (k + 1)))) +
          wVarOn w γ (Icc (t n) (t (n + 1)))
        ≤ wVarOn w γ (Icc (t 0) (t n)) + wVarOn w γ (Icc (t n) (t (n + 1))) := by gcongr
      _ ≤ wVarOn w γ (Icc (t 0) (t n) ∪ Icc (t n) (t (n + 1))) :=
          wVarOn_add_le_union w γ fun x hx y hy => hx.2.trans hy.1
      _ ≤ wVarOn w γ (Icc (t 0) (t (n + 1))) :=
          wVarOn_mono w γ (union_subset (Icc_subset_Icc le_rfl (ht n.le_succ))
            (Icc_subset_Icc (ht (Nat.zero_le n)) le_rfl))

/-- **Weighted variation is bounded by weighted length.** For a path on `[a, b]`, every
`ℕ`-indexed weighted chord sum of its extension to `ℝ` is a `Fin`-indexed partition sum of
`wLength`. The latter is the functional whose lower semicontinuity under uniform convergence is
`lowerSemicontinuous_wLength`. -/
theorem wVarOn_le_wLength {a b : ℝ} [Fact (a ≤ b)] (w : α → ℝ≥0∞) (γ : C(Icc a b, α)) :
    wVarOn w (IccExtend (Fact.out : a ≤ b) ⇑γ) (Icc a b) ≤ wLength w γ := by
  set γe := IccExtend (Fact.out : a ≤ b) ⇑γ with hγe
  have hext : ∀ (r : ℝ) (hr : r ∈ Icc a b), γe r = γ ⟨r, hr⟩ := fun r hr =>
    IccExtend_of_mem _ _ hr
  refine iSup_le fun p => ?_
  obtain ⟨n, z, hz, zs⟩ := p
  set u : Fin (n + 1) → Icc a b := fun k => ⟨z k, zs k⟩ with hu
  have humono : Monotone u := fun i j hij => by
    show z i ≤ z j
    exact hz (Fin.le_iff_val_le_val.1 hij)
  refine le_iSup_of_le n (le_iSup_of_le ⟨u, humono⟩ ?_)
  simp only
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold wChord wTerm
  have hinf : (⨅ r ∈ Icc (z i) (z (i + 1)), w (γe r)) ≤
      ⨅ s ∈ Icc (u i.castSucc) (u i.succ), w (γ s) := by
    refine le_iInf₂ fun s hs => ?_
    have h1 : (s : ℝ) ∈ Icc (z i) (z (i + 1)) := ⟨hs.1, hs.2⟩
    refine (iInf₂_le (s : ℝ) h1).trans (le_of_eq ?_)
    rw [hext s s.2]
  have h1 : γe (z (i + 1)) = γ (u i.succ) := hext _ _
  have h2 : γe (z i) = γ (u i.castSucc) := hext _ _
  rw [h1, h2, edist_comm]
  exact mul_le_mul_left hinf _


/-- **Weighted variation is monotone in the weight.** -/
theorem wVarOn_mono_weight {w w' : α → ℝ≥0∞} (h : ∀ y, w y ≤ w' y) (γ : ℝ → α) (s : Set ℝ) :
    wVarOn w γ s ≤ wVarOn w' γ s :=
  iSup_mono fun _ => Finset.sum_le_sum fun i _ =>
    by unfold wChord; gcongr with r _; exact h (γ r)
end Variation

end Thurston
