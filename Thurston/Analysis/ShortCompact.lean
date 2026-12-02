module

public import Thurston.Analysis.BacktrackCost
public import Thurston.Analysis.WeightedLengthUpper

@[expose] public section

/-! # Compactness of short curves (step L6, "pass to a uniformly convergent subsequence")

If the weight is `≥ c > 0` everywhere (the `ε ds₀` term) and the weighted lengths of a sequence of
curves are bounded by `Lw < ∞`, then the `d₀`-variations are `≤ Lw / c`, the curves have Lipschitz
reparametrisations with the common constant `(Lw / c)` and no larger weighted length
(`exists_lipschitz_wLength_le`), and a subsequence converges uniformly
(`exists_tendsto_subseq_of_lipschitz`).

* `exists_tendsto_subseq_of_wLength_le`, `false_of_limit_trichotomy`, `exists_unit_reparam`,
  `eventually_le_wLength_of_mapsTo` (case (f)), `exists_subarc_of_comp` (sub-arcs through a reparametrisation),
  `exists_slack_mapsTo`, `exists_subarc_of_comp'` (general orders), `transverse_le_of_comp`,
  `le_div_of_ofReal_mul_le`, `tendsto_div_exp` (`δ_n → 0`).
-/

open Set Filter Topology
open scoped ENNReal NNReal

namespace Thurston

/-- **Short curves have uniformly convergent Lipschitz reparametrisations.** -/
theorem exists_tendsto_subseq_of_wLength_le {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    {w : Y → ℝ≥0∞} {c : ℝ≥0∞} (hc0 : c ≠ 0) (hcw : ∀ y, c ≤ w y) {Lw : ℝ≥0∞} (hLw : Lw ≠ ⊤)
    (g : ℕ → C(Icc (0 : ℝ) 1, Y)) (hg : ∀ n, wLength w (g n) ≤ Lw) :
    ∃ (g' : ℕ → C(Icc (0 : ℝ) 1, Y)) (K : ℝ≥0), (∀ n, LipschitzWith K (g' n)) ∧
      (∀ n, wLength w (g' n) ≤ wLength w (g n)) ∧
      (∀ n, ∃ Φ : C(Icc (0 : ℝ) 1, Icc (0 : ℝ) 1), Monotone Φ ∧ Function.Surjective Φ ∧
        (g' n).comp Φ = g n) ∧
      ∃ γ : C(Icc (0 : ℝ) 1, Y), LipschitzWith K γ ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (g' ∘ φ) atTop (𝓝 γ) := by
  set L : ℝ := (Lw / c).toReal with hL
  have hLt : Lw / c ≠ ⊤ := ENNReal.div_ne_top hLw hc0
  have hvar : ∀ n, eVariationOn (fun s => g n (projIcc 0 1 zero_le_one s)) (Icc 0 1) ≤
      ENNReal.ofReal L := fun n => by
    rw [hL, ENNReal.ofReal_toReal hLt, ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inr hLw)]
    rw [mul_comm]
    exact (const_mul_eVariationOn_le_wLength (g n) fun s => hcw _).trans (hg n)
  choose g' hg'lip hg'len hg'Φ using fun n =>
    exists_lipschitz_wLength_le_comp w (g n) ENNReal.toReal_nonneg
    (hvar n)
  obtain ⟨γ, hγ, φ, hφ, hlim⟩ := exists_tendsto_subseq_of_lipschitz g' hg'lip
  exact ⟨g', _, hg'lip, hg'len, hg'Φ, γ, hγ, φ, hφ, hlim⟩


/-- **The limit-step trichotomy** (L6, draft lines 494-507): a uniform limit `γ` of curves with
weighted length `≤ L < ∞` (lower semicontinuous weight) cannot meet both `V` and its complement when
that forces infinite weighted length (case (e)); hence it lies wholly in `Vᶜ` (case (f)) or wholly
in `V` (case (g)), each excluded by its own hypothesis. -/
theorem false_of_limit_trichotomy {Y : Type*} [MetricSpace Y] {V : Set Y} {w : Y → ℝ≥0∞}
    (hw : LowerSemicontinuous w) {ι : Type*} {l : Filter ι} [l.NeBot]
    {γs : ι → C(Icc (0 : ℝ) 1, Y)} {γ : C(Icc (0 : ℝ) 1, Y)} (hlim : Tendsto γs l (𝓝 γ))
    {L : ℝ≥0∞} (hL : L ≠ ⊤) (hlen : ∀ᶠ i in l, wLength w (γs i) ≤ L)
    (he : (∃ a, γ a ∈ V) → (∃ b, γ b ∉ V) → wLength w γ = ⊤)
    (hf : (∀ a, γ a ∉ V) → False) (hg : (∀ a, γ a ∈ V) → False) : False := by
  by_cases hallV : ∀ a, γ a ∈ V
  · exact hg hallV
  push Not at hallV
  by_cases hsomeV : ∃ a, γ a ∈ V
  · have htop := he hsomeV hallV
    have hle := wLength_le_of_tendsto hw hlim hlen
    rw [htop, top_le_iff] at hle
    exact hL hle
  · push Not at hsomeV
    exact hf hsomeV

/-- **Affine reparametrisation onto `[0, 1]`** (circles are parametrised on `[-π, π]`): a curve on
`[a, b]` (`a < b`) has a reparametrisation on `[0, 1]` with the same endpoints, the same image and no
larger weighted length. The monotone map from `[a, b]` records how to recover each subarc. -/
theorem exists_unit_reparam_with_map {Y : Type*} [PseudoMetricSpace Y] (w : Y → ℝ≥0∞) {a b : ℝ}
    (hab : a < b) (γ : C(Icc a b, Y)) :
    ∃ γ' : C(Icc (0 : ℝ) 1, Y), wLength w γ' ≤ wLength w γ ∧
      γ' ⟨0, left_mem_Icc.2 zero_le_one⟩ = γ ⟨a, left_mem_Icc.2 hab.le⟩ ∧
      γ' ⟨1, right_mem_Icc.2 zero_le_one⟩ = γ ⟨b, right_mem_Icc.2 hab.le⟩ ∧
      Set.range γ' = Set.range γ ∧
      ∃ A : C(Icc a b, Icc (0 : ℝ) 1), Monotone A ∧ Function.Surjective A ∧ γ'.comp A = γ := by
  haveI : Fact (a ≤ b) := ⟨hab.le⟩
  have hba : 0 < b - a := sub_pos.2 hab
  -- `B s = a + (b - a) s` and `A x = (x - a)/(b - a)`
  set B : C(Icc (0 : ℝ) 1, Icc a b) := ⟨fun s => ⟨a + (b - a) * s, by
      constructor <;> nlinarith [s.2.1, s.2.2]⟩, by fun_prop⟩ with hB
  set A : C(Icc a b, Icc (0 : ℝ) 1) := ⟨fun x => ⟨(x - a) / (b - a), by
      constructor
      · exact div_nonneg (by linarith [x.2.1]) hba.le
      · rw [div_le_one hba]; linarith [x.2.2]⟩, by fun_prop⟩ with hA
  have hBA : ∀ x, B (A x) = x := fun x => by
    apply Subtype.ext
    show a + (b - a) * ((x - a) / (b - a)) = x
    field_simp; ring
  have hAB : ∀ s, A (B s) = s := fun s => by
    apply Subtype.ext
    show (a + (b - a) * s - a) / (b - a) = s
    field_simp; ring
  set γ' := γ.comp B with hγ'
  have hAm : Monotone A := fun x y hxy => by
    show (x - a) / (b - a) ≤ (y - a) / (b - a)
    exact div_le_div_of_nonneg_right (by linarith [show (x : ℝ) ≤ y from hxy]) hba.le
  have hAs : Function.Surjective A := fun s => ⟨B s, hAB s⟩
  have hcomp : γ'.comp A = γ := by ext x; simp [hγ', hBA]
  refine ⟨γ', ?_, ?_, ?_, ?_, A, hAm, hAs, hcomp⟩
  · have := wLength_le_comp w A hAm hAs γ'
    rwa [hcomp] at this
  · show γ (B _) = _; congr 1; apply Subtype.ext; simp [hB]
  · show γ (B _) = _; congr 1; apply Subtype.ext; simp [hB]
  · ext y
    constructor
    · rintro ⟨s, rfl⟩; exact ⟨B s, rfl⟩
    · rintro ⟨x, rfl⟩; exact ⟨A x, by simp [hγ', hBA]⟩

/-- Affine reparametrisation preserving endpoints and image, with a weighted length bound. -/
theorem exists_unit_reparam {Y : Type*} [PseudoMetricSpace Y] (w : Y → ℝ≥0∞) {a b : ℝ}
    (hab : a < b) (γ : C(Icc a b, Y)) :
    ∃ γ' : C(Icc (0 : ℝ) 1, Y), wLength w γ' ≤ wLength w γ ∧
      γ' ⟨0, left_mem_Icc.2 zero_le_one⟩ = γ ⟨a, left_mem_Icc.2 hab.le⟩ ∧
      γ' ⟨1, right_mem_Icc.2 zero_le_one⟩ = γ ⟨b, right_mem_Icc.2 hab.le⟩ ∧
      Set.range γ' = Set.range γ := by
  obtain ⟨γ', hlen, hleft, hright, hrange, -⟩ := exists_unit_reparam_with_map w hab γ
  exact ⟨γ', hlen, hleft, hright, hrange⟩

/-- **Case (f) of the limit step**: if the limit lies in the open set `O` where the weight is `≥ N`,
the approximants eventually lie in `O`, and each with a chord of length `≥ s` has weighted length
`≥ N s` (draft line 507: `≥ N s > 1`). -/
theorem eventually_le_wLength_of_mapsTo {Y : Type*} [MetricSpace Y] {O : Set Y} (hO : IsOpen O)
    {w : Y → ℝ≥0∞} {N : ℝ≥0∞} (hNw : ∀ y ∈ O, N ≤ w y) {ι : Type*} {l : Filter ι}
    {γs : ι → C(Icc (0 : ℝ) 1, Y)} {γ : C(Icc (0 : ℝ) 1, Y)} (hlim : Tendsto γs l (𝓝 γ))
    (hγO : ∀ a, γ a ∈ O) {s : ℝ≥0∞}
    (hchord : ∀ i, ∃ u v : Icc (0 : ℝ) 1, u ≤ v ∧ s ≤ edist (γs i u) (γs i v)) :
    ∀ᶠ i in l, N * s ≤ wLength w (γs i) := by
  have hev : ∀ᶠ i in l, MapsTo (γs i) univ O :=
    hlim.eventually (ContinuousMap.eventually_mapsTo isCompact_univ hO fun a _ => hγO a)
  filter_upwards [hev] with i hi
  obtain ⟨u, v, huv, hs⟩ := hchord i
  calc N * s ≤ N * edist (γs i u) (γs i v) := by gcongr
    _ ≤ wLength w (γs i) :=
      const_mul_edist_le_wLength huv fun r _ => hNw _ (hi (mem_univ r))

/-- **Transfer of sub-arcs through a reparametrisation** (L6(e)): if `g = g' ∘ Φ` with `Φ` a
monotone surjection of `[0, 1]`, every sub-arc `g'|[a, b]` is traced by a sub-arc `g|[θ_a, θ_b]` with
the same endpoints and image inside `g'([a, b])`. -/
theorem exists_subarc_of_comp {Y : Type*} [TopologicalSpace Y] {g g' : C(Icc (0 : ℝ) 1, Y)}
    {Φ : C(Icc (0 : ℝ) 1, Icc (0 : ℝ) 1)} (hΦm : Monotone Φ) (hΦs : Function.Surjective Φ)
    (hcomp : g'.comp Φ = g) {a b : Icc (0 : ℝ) 1} (hab : a ≤ b) :
    ∃ θa θb : Icc (0 : ℝ) 1, θa ≤ θb ∧ g θa = g' a ∧ g θb = g' b ∧
      ∀ θ, θa ≤ θ → θ ≤ θb → ∃ s, a ≤ s ∧ s ≤ b ∧ g θ = g' s := by
  obtain ⟨θa, hθa⟩ := hΦs a
  obtain ⟨θb, hθb⟩ := hΦs b
  have hg : ∀ θ, g θ = g' (Φ θ) := fun θ => by rw [← hcomp]; rfl
  by_cases hle : θa ≤ θb
  · refine ⟨θa, θb, hle, by rw [hg, hθa], by rw [hg, hθb], fun θ h1 h2 => ⟨Φ θ, ?_, ?_, hg θ⟩⟩
    · rw [← hθa]; exact hΦm h1
    · rw [← hθb]; exact hΦm h2
  · -- then `Φ` is constant `= a = b` between them
    push Not at hle
    have hba : b ≤ a := by rw [← hθa, ← hθb]; exact hΦm hle.le
    have hab' : a = b := le_antisymm hab hba
    refine ⟨θa, θa, le_rfl, by rw [hg, hθa], by rw [hg, hθa, hab'], fun θ h1 h2 =>
      ⟨a, le_rfl, hab, ?_⟩⟩
    rw [le_antisymm h2 h1, hg, hθa]

/-- **Slack around a segment mapped into an open set** (L6(e): the larger interval of
`transverse_ray`): if a continuous curve maps `[a, b]` into an open `B`, it maps a strictly larger
closed interval `[a₀, b₀]` into `B`. -/
theorem exists_slack_mapsTo {X : Type*} [TopologicalSpace X] {f : ℝ → X} (hf : Continuous f)
    {B : Set X} (hB : IsOpen B) {a b : ℝ} (hab : a ≤ b) (hmaps : MapsTo f (Icc a b) B) :
    ∃ a₀ b₀ : ℝ, a₀ < a ∧ b < b₀ ∧ MapsTo f (Icc a₀ b₀) B := by
  obtain ⟨δ, hδ, hthick⟩ := (isCompact_Icc (a := a) (b := b)).exists_thickening_subset_open
    (hB.preimage hf) (fun x hx => hmaps hx)
  refine ⟨a - δ / 2, b + δ / 2, by linarith, by linarith, fun x hx => hthick ?_⟩
  rw [Metric.mem_thickening_iff]
  refine ⟨max a (min x b), ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩, ?_⟩
  rw [Real.dist_eq, abs_lt]
  constructor
  · have : max a (min x b) ≤ max a x := max_le_max le_rfl (min_le_left _ _)
    have : max a x ≤ x + δ / 2 := max_le (by linarith [hx.1]) (by linarith)
    linarith
  · have : min x b ≤ max a (min x b) := le_max_right _ _
    have : x - δ / 2 ≤ min x b := le_min (by linarith) (by linarith [hx.2])
    linarith

/-- **Sub-arcs through a monotone surjection, general orders** (as `exists_subarc_of_comp`, for any
linear orders and plain functions: the composite reparametrisation of the testing circles). -/
theorem exists_subarc_of_comp' {K L Y : Type*} [LinearOrder K] [LinearOrder L] {g : K → Y}
    {g' : L → Y} {Φ : K → L} (hΦm : Monotone Φ) (hΦs : Function.Surjective Φ)
    (hcomp : ∀ θ, g θ = g' (Φ θ)) {a b : L} (hab : a ≤ b) :
    ∃ θa θb : K, θa ≤ θb ∧ g θa = g' a ∧ g θb = g' b ∧
      ∀ θ, θa ≤ θ → θ ≤ θb → ∃ s, a ≤ s ∧ s ≤ b ∧ g θ = g' s := by
  obtain ⟨θa, hθa⟩ := hΦs a
  obtain ⟨θb, hθb⟩ := hΦs b
  by_cases hle : θa ≤ θb
  · refine ⟨θa, θb, hle, by rw [hcomp, hθa], by rw [hcomp, hθb],
      fun θ h1 h2 => ⟨Φ θ, ?_, ?_, hcomp θ⟩⟩
    · rw [← hθa]; exact hΦm h1
    · rw [← hθb]; exact hΦm h2
  · push Not at hle
    have hba : b ≤ a := by rw [← hθa, ← hθb]; exact hΦm hle.le
    have hab' : a = b := le_antisymm hab hba
    refine ⟨θa, θa, le_rfl, by rw [hcomp, hθa], by rw [hcomp, hθa, hab'], fun θ h1 h2 =>
      ⟨a, le_rfl, hab, ?_⟩⟩
    rw [le_antisymm h2 h1, hcomp, hθa]

/-- **Transverse bounds pass to reparametrisations** (L6(e), the `δ_n` hypothesis of
`im_eq_of_tendsto`): if every sub-arc of `g` mapped into `W` has `K |Δ Im Zc| ≤ L`, and
`g = g' ∘ Φ` with `Φ` monotone surjective, then every sub-arc of `g'` mapped into `W` does too. -/
theorem transverse_le_of_comp {K' L' X : Type*} [LinearOrder K'] [LinearOrder L'] {g : K' → X}
    {g' : L' → X} {Φ : K' → L'} (hΦm : Monotone Φ) (hΦs : Function.Surjective Φ)
    (hcomp : ∀ θ, g θ = g' (Φ θ)) {W : Set X} {Zc : X → ℂ} {K L : ℝ≥0∞}
    (hg : ∀ θa θb : K', θa ≤ θb → (∀ θ, θa ≤ θ → θ ≤ θb → g θ ∈ W) →
      K * ENNReal.ofReal |(Zc (g θb)).im - (Zc (g θa)).im| ≤ L)
    {a b : L'} (hab : a ≤ b) (hW : ∀ s, a ≤ s → s ≤ b → g' s ∈ W) :
    K * ENNReal.ofReal |(Zc (g' b)).im - (Zc (g' a)).im| ≤ L := by
  obtain ⟨θa, θb, hθ, ha, hb, hin⟩ := exists_subarc_of_comp' hΦm hΦs hcomp hab
  have := hg θa θb hθ fun θ h1 h2 => by
    obtain ⟨s, hs1, hs2, hs⟩ := hin θ h1 h2
    rw [hs]; exact hW s hs1 hs2
  rwa [ha, hb] at this

/-- From an ENNReal bound `k · x ≤ L` (reals, `k > 0`, `x ≥ 0`) to `x ≤ L / k`. -/
theorem le_div_of_ofReal_mul_le {k x L : ℝ} (hk : 0 < k) (hx : 0 ≤ x) (hL : 0 ≤ L)
    (h : ENNReal.ofReal k * ENNReal.ofReal x ≤ ENNReal.ofReal L) : x ≤ L / k := by
  rw [← ENNReal.ofReal_mul hk.le, ENNReal.ofReal_le_ofReal_iff hL] at h
  rw [le_div_iff₀ hk]; linarith

/-- **`δ_n → 0`** (L6(e)): `L / (c e^{2 t_n}) → 0` as `t_n → ∞`, for `c > 0`. -/
theorem tendsto_div_exp {c L : ℝ} (hc : 0 < c) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) :
    Tendsto (fun n => L / (c * Real.exp (2 * t n))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => c * Real.exp (2 * t n)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp ((tendsto_id.const_mul_atTop two_pos).comp ht)).const_mul_atTop hc
  have h2 := h1.inv_tendsto_atTop.const_mul L
  rw [mul_zero] at h2
  refine h2.congr fun n => ?_
  simp only [Pi.inv_apply]
  rw [div_eq_mul_inv]
end Thurston
