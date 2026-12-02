module

public import Thurston.Analysis.WeightedLengthUpper
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-! # Weighted length of a backtracking reparametrisation (step L6(e))

A loop following a leaf is `c ∘ θ` for a trajectory `c` and a continuous, possibly backtracking,
flat-time function `θ` (`leaf_lift`). The manuscript's trajectory cost "allows backtracking": if `θ`
crosses `[s₀, s₁]`, then the weighted length of `c ∘ θ` is at least the weighted variation of `c` on
`[s₀, s₁]`.

**Proof.** For a partition `s₀ ≤ z₀ ≤ … ≤ z_n ≤ s₁`, let `β_k` be the first time `θ` reaches
`z_{k+1}` and `α_k` the last time before `β_k` at which `θ ≤ z_k`. Then `θ([α_k, β_k]) ⊆
[z_k, z_{k+1}]`, the intervals are ordered, and each weighted chord of `c` is at most the weighted
term of `c ∘ θ` on `[α_k, β_k]`.

* `exists_first_hit`, `exists_last_hit`: hitting times.
* `wVarOn_le_wLength_comp`; `wLength_eq_top_of_unbounded` and its family version
  `wLength_eq_top_of_unbounded_family` (flat times given separately on subarcs).
-/

open Set Filter Topology
open scoped ENNReal

noncomputable section

namespace Thurston

/-- **First hitting time.** -/
theorem exists_first_hit {θ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hθ : ContinuousOn θ (Icc a b))
    {v : ℝ} (hva : θ a ≤ v) (hvb : v ≤ θ b) :
    ∃ β ∈ Icc a b, θ β = v ∧ ∀ r ∈ Icc a b, r < β → θ r < v := by
  set T := {r | r ∈ Icc a b ∧ v ≤ θ r} with hT
  have hTc : IsClosed T := hθ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hTne : T.Nonempty := ⟨b, ⟨hab, le_rfl⟩, hvb⟩
  have hTb : BddBelow T := ⟨a, fun r hr => hr.1.1⟩
  set β := sInf T with hβ
  have hβT : β ∈ T := hTc.csInf_mem hTne hTb
  refine ⟨β, hβT.1, ?_, fun r hr hrβ => ?_⟩
  · obtain ⟨r, hr, hrv⟩ := intermediate_value_Icc hβT.1.1 (hθ.mono (Icc_subset_Icc le_rfl hβT.1.2))
      ⟨hva, hβT.2⟩
    have hrT : r ∈ T := ⟨⟨hr.1, hr.2.trans hβT.1.2⟩, hrv.ge⟩
    have : β ≤ r := csInf_le hTb hrT
    rw [le_antisymm hr.2 this] at hrv
    exact hrv
  · by_contra hcon
    push Not at hcon
    exact absurd (csInf_le hTb ⟨hr, hcon⟩) (not_le.2 hrβ)

/-- **Last hitting time before `β`.** -/
theorem exists_last_hit {θ : ℝ → ℝ} {a β : ℝ} (haβ : a ≤ β) (hθ : ContinuousOn θ (Icc a β))
    {u : ℝ} (hua : θ a ≤ u) (hub : u ≤ θ β) :
    ∃ α ∈ Icc a β, θ α = u ∧ ∀ r ∈ Icc a β, α < r → u < θ r := by
  set S := {r | r ∈ Icc a β ∧ θ r ≤ u} with hS
  have hSc : IsClosed S := hθ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hSne : S.Nonempty := ⟨a, ⟨le_rfl, haβ⟩, hua⟩
  have hSb : BddAbove S := ⟨β, fun r hr => hr.1.2⟩
  set α := sSup S with hα
  have hαS : α ∈ S := hSc.csSup_mem hSne hSb
  refine ⟨α, hαS.1, ?_, fun r hr hαr => ?_⟩
  · obtain ⟨r, hr, hru⟩ := intermediate_value_Icc hαS.1.2 (hθ.mono (Icc_subset_Icc hαS.1.1 le_rfl))
      ⟨hαS.2, hub⟩
    have hrS : r ∈ S := ⟨⟨hαS.1.1.trans hr.1, hr.2⟩, hru.le⟩
    have : r ≤ α := le_csSup hSb hrS
    rw [le_antisymm this hr.1] at hru
    exact hru
  · by_contra hcon
    push Not at hcon
    exact absurd (le_csSup hSb ⟨hr, hcon⟩) (not_le.2 hαr)

variable {α : Type*} [PseudoMetricSpace α]

/-- Partition sums of weighted terms along a monotone sequence are bounded by the weighted length. -/
theorem sum_wTerm_le_wLength {K : Type*} [TopologicalSpace K] [LinearOrder K] [CompactIccSpace K]
    (w : α → ℝ≥0∞) (γ : C(K, α)) {p : ℕ → K} (hp : Monotone p) (m : ℕ) :
    ∑ j ∈ Finset.range m, wTerm w (p j) (p (j + 1)) (Icc (p j) (p (j + 1))) γ ≤ wLength w γ := by
  refine le_iSup_of_le m (le_iSup_of_le ⟨fun i : Fin (m + 1) => p i,
    fun i j hij => hp (Fin.le_def.1 hij)⟩ (le_of_eq ?_))
  rw [← Fin.sum_univ_eq_sum_range (fun j => wTerm w (p j) (p (j + 1)) (Icc (p j) (p (j + 1))) γ)]
  rfl

/-- **Weighted length of a backtracking reparametrisation.** If `γ = c ∘ θ` on `[a, b]` with `θ`
continuous, `θ a ≤ s₀` and `s₁ ≤ θ b`, then `wVarOn w c [s₀, s₁] ≤ wLength w γ`. -/
theorem wVarOn_le_wLength_comp (w : α → ℝ≥0∞) {a b : ℝ} [Fact (a ≤ b)] (γ : C(Icc a b, α))
    (c : ℝ → α) {θ : ℝ → ℝ} (hθ : ContinuousOn θ (Icc a b)) (hγ : ∀ r : Icc a b, γ r = c (θ r))
    {s₀ s₁ : ℝ} (h0 : θ a ≤ s₀) (h1 : s₁ ≤ θ b) :
    wVarOn w c (Icc s₀ s₁) ≤ wLength w γ := by
  have hab : a ≤ b := Fact.out
  refine iSup_le fun P => ?_
  obtain ⟨n, z, hzm, hzs⟩ := P
  -- hitting times
  have hβ : ∀ k, ∃ β ∈ Icc a b, θ β = z (k + 1) ∧ ∀ r ∈ Icc a b, r < β → θ r < z (k + 1) :=
    fun k => exists_first_hit hab hθ (h0.trans (hzs (k + 1)).1) ((hzs (k + 1)).2.trans h1)
  choose β hβmem hβval hβbefore using hβ
  have hα : ∀ k, ∃ x ∈ Icc a (β k), θ x = z k ∧ ∀ r ∈ Icc a (β k), x < r → z k < θ r :=
    fun k => exists_last_hit (hβmem k).1 (hθ.mono (Icc_subset_Icc le_rfl (hβmem k).2))
      (h0.trans (hzs k).1) (by rw [hβval k]; exact hzm k.le_succ)
  choose A hAmem hAval hAafter using hα
  have hAI : ∀ k, A k ∈ Icc a b := fun k => ⟨(hAmem k).1, (hAmem k).2.trans (hβmem k).2⟩
  -- the band property
  have hband : ∀ k, ∀ r ∈ Icc (A k) (β k), θ r ∈ Icc (z k) (z (k + 1)) := by
    intro k r hr
    have hrI : r ∈ Icc a (β k) := ⟨(hAmem k).1.trans hr.1, hr.2⟩
    constructor
    · rcases hr.1.lt_or_eq with h | h
      · exact (hAafter k r hrI h).le
      · rw [← h, hAval k]
    · rcases hr.2.lt_or_eq with h | h
      · exact (hβbefore k r ⟨hrI.1, hr.2.trans (hβmem k).2⟩ h).le
      · rw [h, hβval k]
  -- ordering
  have hβA : ∀ k, β k ≤ A (k + 1) := by
    intro k
    have hβle : β k ≤ β (k + 1) := by
      by_contra hcon
      push Not at hcon
      have := hβbefore k (β (k + 1)) (hβmem (k + 1)) hcon
      rw [hβval (k + 1)] at this
      exact absurd (hzm (k + 1).le_succ) (not_le.2 this)
    by_contra hcon
    push Not at hcon
    have := hAafter (k + 1) (β k) ⟨(hβmem k).1, hβle⟩ hcon
    rw [hβval k] at this
    exact lt_irrefl _ this
  -- the partition
  set p : ℕ → Icc a b := fun j =>
    if j % 2 = 0 then ⟨A (j / 2), hAI (j / 2)⟩ else ⟨β (j / 2), hβmem (j / 2)⟩ with hp
  have hpe : ∀ k, p (2 * k) = ⟨A k, hAI k⟩ := fun k => by
    have h1 : 2 * k % 2 = 0 := by omega
    have h2 : 2 * k / 2 = k := by omega
    simp only [hp, h1, h2, ite_true]
  have hpo : ∀ k, p (2 * k + 1) = ⟨β k, hβmem k⟩ := fun k => by
    have h1 : (2 * k + 1) % 2 = 1 := by omega
    have h2 : (2 * k + 1) / 2 = k := by omega
    simp only [hp, h1, h2, one_ne_zero, ite_false]
  have hpm : Monotone p := by
    refine monotone_nat_of_le_succ fun j => ?_
    rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
    · rw [hpe, hpo]; exact (hAmem k).2
    · rw [hpo, show 2 * k + 1 + 1 = 2 * (k + 1) by ring, hpe]; exact hβA k
  -- termwise comparison
  have hterm : ∀ k, wChord w c z k ≤
      wTerm w (p (2 * k)) (p (2 * k + 1)) (Icc (p (2 * k)) (p (2 * k + 1))) γ := by
    intro k
    rw [hpe, hpo]
    unfold wChord wTerm
    rw [hγ, hγ]
    simp only
    rw [hAval k, hβval k, edist_comm]
    gcongr
    refine le_iInf₂ fun s hs => ?_
    rw [hγ]
    exact iInf₂_le (θ s) (hband k s ⟨hs.1, hs.2⟩)
  calc ∑ i ∈ Finset.range n, wChord w c z i
      ≤ ∑ k ∈ Finset.range n,
          wTerm w (p (2 * k)) (p (2 * k + 1)) (Icc (p (2 * k)) (p (2 * k + 1))) γ :=
        Finset.sum_le_sum fun k _ => hterm k
    _ = ∑ j ∈ (Finset.range n).image (2 * ·),
          wTerm w (p j) (p (j + 1)) (Icc (p j) (p (j + 1))) γ := by
        rw [Finset.sum_image fun x _ y _ hxy => by simpa using hxy]
    _ ≤ ∑ j ∈ Finset.range (2 * n), wTerm w (p j) (p (j + 1)) (Icc (p j) (p (j + 1))) γ := by
        refine Finset.sum_le_sum_of_subset fun j hj => ?_
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hj
        rw [Finset.mem_range] at hk ⊢
        omega
    _ ≤ wLength w γ := sum_wTerm_le_wLength w γ hpm _


/-- **Infinite weight on a nonconstant piece gives infinite weighted length** (the critical-set case of
step L6(e): `nullWeight = ⊤` on the singular rays). -/
theorem wLength_eq_top_of_top {K : Type*} [TopologicalSpace K] [LinearOrder K] [CompactIccSpace K]
    (w : α → ℝ≥0∞) (γ : C(K, α)) {s t : K} (hst : s ≤ t) (htop : ∀ r ∈ Icc s t, w (γ r) = ⊤)
    (hne : edist (γ s) (γ t) ≠ 0) : wLength w γ = ⊤ := by
  set p : ℕ → K := fun j => if j = 0 then s else t with hp
  have hpm : Monotone p := monotone_nat_of_le_succ fun j => by
    by_cases hj : j = 0
    · simp [hp, hj, hst]
    · simp [hp, hj]
  have h := sum_wTerm_le_wLength w γ hpm 1
  have e0 : p 0 = s := by simp [hp]
  have e1 : p 1 = t := by simp [hp]
  rw [Finset.sum_range_one, e0, show 0 + 1 = 1 from rfl, e1] at h
  have hinf : (⨅ r ∈ Icc s t, w (γ r)) = ⊤ := by
    refine le_antisymm le_top (le_iInf₂ fun r hr => (htop r hr).ge)
  have hterm : wTerm w s t (Icc s t) γ = ⊤ := by
    unfold wTerm
    rw [hinf, ENNReal.top_mul hne]
  rw [hterm] at h
  exact top_le_iff.1 h

/-- **Restriction to a subinterval does not increase weighted length.** -/
theorem wLength_restrict_le (w : α → ℝ≥0∞) {a b a' b' : ℝ} (ha : a ≤ a') (hb : b' ≤ b)
    (γ : C(Icc a b, α)) :
    wLength w (γ.comp ⟨Set.inclusion (Icc_subset_Icc ha hb), continuous_inclusion _⟩) ≤
      wLength w γ := by
  refine iSup_le fun n => iSup_le fun u => ?_
  set ι : Icc a' b' → Icc a b := Set.inclusion (Icc_subset_Icc ha hb) with hι
  have hιm : Monotone ι := fun x y hxy => hxy
  refine le_iSup_of_le n (le_iSup_of_le ⟨ι ∘ u.1, hιm.comp u.2⟩ (Finset.sum_le_sum fun i _ => ?_))
  unfold wTerm
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, Function.comp]
  gcongr
  refine le_iInf₂ fun r hr => ?_
  have hr' : (r : ℝ) ∈ Icc a' b' :=
    ⟨(u.1 i.castSucc).2.1.trans (Subtype.coe_le_coe.2 hr.1),
      (Subtype.coe_le_coe.2 hr.2).trans (u.1 i.succ).2.2⟩
  refine (iInf₂_le (⟨r, hr'⟩ : Icc a' b') ⟨hr.1, hr.2⟩).trans_eq ?_
  rfl

/-- **Unbounded flat times give infinite weighted length** (step L6(e)): if every interval
`[T_j, T_{j+1}]` costs at least `κ > 0` for `c`, and `θ` sweeps `[T_0, T_N]` for every `N` along
`γ = c ∘ θ`, then `wLength w γ = ⊤` (backtracking allowed). -/
theorem wLength_eq_top_of_unbounded (w : α → ℝ≥0∞) {a b : ℝ} [Fact (a ≤ b)] (γ : C(Icc a b, α))
    (c : ℝ → α) {θ : ℝ → ℝ} (hθ : ContinuousOn θ (Icc a b)) (hγ : ∀ r : Icc a b, γ r = c (θ r))
    {T : ℕ → ℝ} (hT : Monotone T) {κ : ℝ≥0∞} (hκ : κ ≠ 0)
    (hcost : ∀ j, κ ≤ wVarOn w c (Icc (T j) (T (j + 1))))
    (hreach : ∀ N, ∃ a' b', a ≤ a' ∧ a' ≤ b' ∧ b' ≤ b ∧ θ a' ≤ T 0 ∧ T N ≤ θ b') :
    wLength w γ = ⊤ := by
  have hN : ∀ N : ℕ, (N : ℝ≥0∞) * κ ≤ wLength w γ := by
    intro N
    obtain ⟨a', b', ha, hab', hb, h0, h1⟩ := hreach N
    have : Fact (a' ≤ b') := ⟨hab'⟩
    set γ' := γ.comp ⟨Set.inclusion (Icc_subset_Icc ha hb), continuous_inclusion _⟩ with hγ'
    have hγ'c : ∀ r : Icc a' b', γ' r = c (θ r) := fun r => hγ _
    calc (N : ℝ≥0∞) * κ = ∑ _j ∈ Finset.range N, κ := by simp
      _ ≤ ∑ j ∈ Finset.range N, wVarOn w c (Icc (T j) (T (j + 1))) :=
          Finset.sum_le_sum fun j _ => hcost j
      _ ≤ wVarOn w c (Icc (T 0) (T N)) := sum_wVarOn_Icc_le w c hT N
      _ ≤ wLength w γ' := wVarOn_le_wLength_comp w γ' c
          (hθ.mono (Icc_subset_Icc ha hb)) hγ'c h0 h1
      _ ≤ wLength w γ := wLength_restrict_le w ha hb γ
  by_contra htop
  have hlt : wLength w γ < ⊤ := lt_top_iff_ne_top.2 htop
  obtain ⟨N, hN'⟩ := ENNReal.exists_nat_gt (ENNReal.div_lt_top hlt.ne hκ).ne
  have := hN N
  rw [ENNReal.div_lt_iff (Or.inl hκ) (Or.inr hlt.ne)] at hN'
  exact absurd this (not_le.2 hN')

/-- **A chord bound for weighted length** (case (f) of the limit step: circles in `O`, where the
weight is `≥ N`, with a chord of `d₀`-length `≥ s` have weighted length `≥ N s`). -/
theorem const_mul_edist_le_wLength {K : Type*} [TopologicalSpace K] [LinearOrder K]
    [CompactIccSpace K] {w : α → ℝ≥0∞} {γ : C(K, α)} {u v : K} (huv : u ≤ v) {c : ℝ≥0∞}
    (hw : ∀ s ∈ Icc u v, c ≤ w (γ s)) : c * edist (γ u) (γ v) ≤ wLength w γ := by
  classical
  set p : ℕ → K := fun j => if j = 0 then u else v with hp
  have hpm : Monotone p := fun i j hij => by
    simp only [hp]
    split_ifs with h1 h2 <;> first | exact le_rfl | exact huv | omega
  refine le_trans ?_ (sum_wTerm_le_wLength w γ hpm 1)
  simp only [Finset.sum_range_one, hp, wTerm, zero_add, if_pos rfl, one_ne_zero, if_false, ite_true,
    ite_false]
  gcongr
  exact le_iInf₂ hw

/-- **Variation bounded by weighted length** (compactness of short circles: the `ε ds₀` term bounds
the `d₀`-length by `1/ε` times the weighted length). If `c ≤ w` along `γ`, then
`c · Var(γ) ≤ wLength w γ`. -/
theorem const_mul_eVariationOn_le_wLength {w : α → ℝ≥0∞} (γ : C(Icc (0 : ℝ) 1, α)) {c : ℝ≥0∞}
    (hw : ∀ s, c ≤ w (γ s)) :
    c * eVariationOn (fun s => γ (projIcc 0 1 zero_le_one s)) (Icc 0 1) ≤ wLength w γ := by
  rw [eVariationOn, ENNReal.mul_iSup]
  refine iSup_le fun p => ?_
  obtain ⟨n, u, hu, hus⟩ := p
  set v : ℕ → Icc (0 : ℝ) 1 := fun j => projIcc 0 1 zero_le_one (u j) with hv
  have hvm : Monotone v := fun i j hij => monotone_projIcc zero_le_one (hu hij)
  refine le_trans ?_ (sum_wTerm_le_wLength w γ hvm n)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [wTerm, hv]
  rw [edist_comm]
  gcongr
  exact le_iInf₂ fun s _ => hw s

/-- **Infinite cost from unbounded flat times, family version** (ANSWER Q0014): the flat times
are given separately on subarcs `[a', b']` (e.g. by `leaf_lift_Icc` on `[s, r]`), each reaching
from below `T 0` to above `T N`. For the downward direction apply it to `u ↦ c (-u)`. -/
theorem wLength_eq_top_of_unbounded_family (w : α → ℝ≥0∞) {a b : ℝ} [Fact (a ≤ b)]
    (γ : C(Icc a b, α)) (c : ℝ → α) {T : ℕ → ℝ} (hT : Monotone T) {κ : ℝ≥0∞} (hκ : κ ≠ 0)
    (hcost : ∀ j, κ ≤ wVarOn w c (Icc (T j) (T (j + 1))))
    (hreach : ∀ N, ∃ a' b', a ≤ a' ∧ a' ≤ b' ∧ b' ≤ b ∧ ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc a' b') ∧
      (∀ r : Icc a b, (r : ℝ) ∈ Icc a' b' → γ r = c (θ r)) ∧ θ a' ≤ T 0 ∧ T N ≤ θ b') :
    wLength w γ = ⊤ := by
  have hN : ∀ N : ℕ, (N : ℝ≥0∞) * κ ≤ wLength w γ := by
    intro N
    obtain ⟨a', b', ha, hab', hb, θ, hθ, hγθ, h0, h1⟩ := hreach N
    have : Fact (a' ≤ b') := ⟨hab'⟩
    set γ' := γ.comp ⟨Set.inclusion (Icc_subset_Icc ha hb), continuous_inclusion _⟩ with hγ'
    have hγ'c : ∀ r : Icc a' b', γ' r = c (θ r) := fun r => hγθ _ r.2
    calc (N : ℝ≥0∞) * κ = ∑ _j ∈ Finset.range N, κ := by simp
      _ ≤ ∑ j ∈ Finset.range N, wVarOn w c (Icc (T j) (T (j + 1))) :=
          Finset.sum_le_sum fun j _ => hcost j
      _ ≤ wVarOn w c (Icc (T 0) (T N)) := sum_wVarOn_Icc_le w c hT N
      _ ≤ wLength w γ' := wVarOn_le_wLength_comp w γ' c hθ hγ'c h0 h1
      _ ≤ wLength w γ := wLength_restrict_le w ha hb γ
  by_contra htop
  have hlt : wLength w γ < ⊤ := lt_top_iff_ne_top.2 htop
  obtain ⟨N, hN'⟩ := ENNReal.exists_nat_gt (ENNReal.div_lt_top hlt.ne hκ).ne
  have := hN N
  rw [ENNReal.div_lt_iff (Or.inl hκ) (Or.inr hlt.ne)] at hN'
  exact absurd this (not_le.2 hN')
end Thurston
