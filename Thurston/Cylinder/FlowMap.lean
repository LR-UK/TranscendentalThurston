module

public import Thurston.Cylinder.SweptArea

@[expose] public section

/-! # The glued flow map from a fixed transversal (Stage 5.2, step 3c)

In 3c a fixed horizontal transversal `I` is flowed along the trajectories for times `|t| < T`, for
every `T = 2^{j+1}`. Li–Zhong's tubes (`s26v_a_tube_exists`) are natural maps on strips around
single trajectories, but their width shrinks with `T`. Here tubes are normalised against a fixed
natural map `G₀` through the transversal and glued.

* `rect a b c d`: the open rectangle `(a, b) × i(c, d)`.
* `exists_normalized_tube` (step A): at a good point `G₀(iy)` (off the critical set) there is a
  natural map `H` on `(-T, T) × i(y - ε, y + ε)` that agrees with `G₀` near the transversal and
  carries every bi-infinite trajectory through `G₀(iy)` for times `|t| < T`.

Li–Zhong's convention is used: trajectories are horizontal (`q c'² = 1`), so the transversal is
vertical (`u = iy`). For vertical trajectories of `q`, apply everything to `-q`.
-/

open Set Filter Topology MeasureTheory Metric Function LiZhongQC Complex
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

/-- The open rectangle `(a, b) × i(c, d)`. -/
def rect (a b c d : ℝ) : Set ℂ := {u : ℂ | u.re ∈ Ioo a b ∧ u.im ∈ Ioo c d}

theorem isOpen_rect (a b c d : ℝ) : IsOpen (rect a b c d) :=
  (isOpen_Ioo.preimage continuous_re).inter (isOpen_Ioo.preimage continuous_im)

theorem convex_rect (a b c d : ℝ) : Convex ℝ (rect a b c d) :=
  ((convex_Ioo a b).linear_preimage reLm).inter ((convex_Ioo c d).linear_preimage imLm)

/-- Equality along the real direction through `w` gives frequent equality in `𝓝[≠] w`. -/
theorem frequently_of_eventually_real {Y : Type*} {f g : ℂ → Y} {w : ℂ}
    (h : ∀ᶠ r : ℝ in 𝓝 0, f (w + r) = g (w + r)) : ∃ᶠ u in 𝓝[≠] w, f u = g u := by
  intro hne
  have hc : Tendsto (fun r : ℝ => w + (r : ℂ)) (𝓝 0) (𝓝 w) :=
    Continuous.tendsto' (f := fun r : ℝ => w + (r : ℂ)) (by fun_prop) 0 w (by simp)
  have ht : Tendsto (fun r : ℝ => w + (r : ℂ)) (𝓝[≠] 0) (𝓝[≠] w) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hc.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    simpa using hr
  obtain ⟨r, h1, h2⟩ := ((ht.eventually hne).and (h.filter_mono nhdsWithin_le_nhds)).exists
  exact h1 h2

universe u

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace ℂ Y] [T2Space Y] [IsManifold 𝓘(ℂ) ω Y]

/-- **Step A: a tube normalised against the transversal map `G₀`.** -/
theorem exists_normalized_tube {q : Y → ℂ → ℂ} (hq : IsHolQuadDiff q) {G₀ : ℂ → Y} {δ ρ₀ : ℝ}
    (hδ : 0 < δ) (hG₀ : ∀ u ∈ rect (-δ) δ (-ρ₀) ρ₀, s26v_a_IsNatAt q G₀ u) {T : ℝ} (hT : 0 < T)
    {y : ℝ} (hy : |y| < ρ₀) (hgood : G₀ (y * I) ∉ s26v_E q) :
    ∃ ε > 0, ∃ H : ℂ → Y, (∀ u ∈ rect (-T) T (y - ε) (y + ε), s26v_a_IsNatAt q H u) ∧
      -ρ₀ < y - ε ∧ y + ε < ρ₀ ∧
      EqOn H G₀ (rect (-min T δ) (min T δ) (y - ε) (y + ε)) ∧
      ∀ c : C(ℝ, Y), s26v_IsTraj q c → c 0 = G₀ (y * I) →
        ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ t ∈ Ioo (-T) T, c t = H (y * I + (σ * t : ℝ)) := by
  set p := G₀ (y * I) with hp
  obtain ⟨ρ, G, hTube⟩ := s26v_a_tube_exists hq hgood hT.le
  obtain ⟨hρ, hG0, hGnat, hinj⟩ := hTube
  -- the transversal trajectory `r ↦ G₀ (iy + r)` and the tube trajectory `r ↦ G r`
  have hδy : ∀ r : ℝ, |r| < δ → y * I + (r : ℂ) ∈ rect (-δ) δ (-ρ₀) ρ₀ := fun r hr => by
    refine ⟨?_, ?_⟩ <;> simp [abs_lt.1 hr, abs_lt.1 hy]
  have ha : ∀ᶠ s in 𝓝 (0 : ℝ), s26v_IsTrajAt q (fun r : ℝ => G₀ (y * I + (r : ℂ))) s := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with s hs
    have hs' : |s| < δ := by simpa [Real.dist_eq] using hs
    have := s26v_a_trajAt_of_natAt (σ := 1) (s := s) (w := y * I) (Or.inl rfl)
      (by simpa using hG₀ _ (hδy s hs'))
    simpa using this
  have hb : ∀ᶠ s in 𝓝 (0 : ℝ), s26v_IsTrajAt q (fun r : ℝ => G (r : ℂ)) s := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show 0 < T + 2 * ρ by positivity)] with s hs
    have hs' : |s| < T + 2 * ρ := by simpa [Real.dist_eq] using hs
    have := s26v_a_trajAt_of_natAt (σ := 1) (s := s) (w := 0) (Or.inl rfl)
      (by
        refine hGnat _ ?_ ?_
        · simp only [zero_add, ofReal_one, one_mul, ofReal_re]
          exact ⟨by linarith [abs_lt.1 hs'], (abs_lt.1 hs').2⟩
        · simp; positivity)
    simpa using this
  obtain ⟨σ, hσ, hloc⟩ := s26v_a_local_unique hq (c := fun r : ℝ => G (r : ℂ))
    (c' := fun r : ℝ => G₀ (y * I + (r : ℂ))) (t := 0) (t' := 0) hb ha (by simp [hG0, hp])
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσC : ((σ : ℂ)) ^ 2 = 1 := by rw [sq]; exact_mod_cast hσσ
  -- the normalised tube
  set H : ℂ → Y := fun u => G ((σ : ℂ) * (u - y * I)) with hH
  set ε := min ρ ((ρ₀ - |y|) / 2) with hε
  have hε0 : 0 < ε := lt_min hρ (by linarith)
  have hερ : ε ≤ ρ := min_le_left _ _
  have hερ₀ : ε ≤ (ρ₀ - |y|) / 2 := min_le_right _ _
  have hHG : ∀ s : ℝ, H (y * I + ((σ * s : ℝ) : ℂ)) = G s := fun s => by
    show G ((σ : ℂ) * (y * I + ((σ * s : ℝ) : ℂ) - y * I)) = G s
    congr 1
    push_cast
    linear_combination (s : ℂ) * hσC
  have hHnat : ∀ u ∈ rect (-T) T (y - ε) (y + ε), s26v_a_IsNatAt q H u := by
    intro u hu
    have hre : |u.re| < T := abs_lt.2 hu.1
    have him : |u.im - y| < ε := abs_lt.2 ⟨by linarith [hu.2.1], by linarith [hu.2.2]⟩
    have hval : (σ : ℂ) * (u - y * I) = -((σ : ℂ) * (y * I)) + (σ : ℂ) * u := by ring
    have hmem : s26v_a_IsNatAt q G (-((σ : ℂ) * (y * I)) + (σ : ℂ) * u) := by
      rw [← hval]
      have hσre : ((σ : ℂ) * (u - y * I)).re = σ * u.re := by simp
      have hσim : ((σ : ℂ) * (u - y * I)).im = σ * (u.im - y) := by simp
      refine hGnat _ ?_ ?_
      · rw [hσre]
        have : |σ * u.re| < T := by
          rcases hσ with rfl | rfl <;> simp only [one_mul, neg_one_mul, abs_neg] <;> exact hre
        exact ⟨by linarith [abs_lt.1 this, hρ], by linarith [abs_lt.1 this, hρ]⟩
      · rw [hσim]
        have : |σ * (u.im - y)| < ε := by
          rcases hσ with rfl | rfl <;> simp only [one_mul, neg_one_mul, abs_neg] <;> exact him
        exact ⟨by linarith [abs_lt.1 this], by linarith [abs_lt.1 this]⟩
    have := s26v_a_natAt_affine (a := -((σ : ℂ) * (y * I))) (σ := (σ : ℂ)) hσC hmem
    refine s26v_a_natAt_congr this (Eventually.of_forall fun u' => ?_)
    show G (-((σ : ℂ) * (y * I)) + (σ : ℂ) * u') = G ((σ : ℂ) * (u' - y * I))
    congr 1; ring
  refine ⟨ε, hε0, H, hHnat, by linarith [neg_abs_le y], by linarith [le_abs_self y], ?_, ?_⟩
  · -- agreement with `G₀` near the transversal
    set m := min T δ with hm
    have hm0 : 0 < m := lt_min hT hδ
    have hRs : rect (-m) m (y - ε) (y + ε) ⊆ rect (-T) T (y - ε) (y + ε) := fun u hu =>
      ⟨⟨by linarith [hu.1.1, min_le_left T δ], by linarith [hu.1.2, min_le_left T δ]⟩, hu.2⟩
    have hR0 : rect (-m) m (y - ε) (y + ε) ⊆ rect (-δ) δ (-ρ₀) ρ₀ := fun u hu =>
      ⟨⟨by linarith [hu.1.1, min_le_right T δ], by linarith [hu.1.2, min_le_right T δ]⟩,
        ⟨by linarith [hu.2.1, neg_abs_le y], by linarith [hu.2.2, le_abs_self y]⟩⟩
    have hyI : y * I ∈ rect (-m) m (y - ε) (y + ε) := by
      refine ⟨?_, ?_⟩ <;> simp [hm0, hε0]
    refine s26v_a_natAt_eqOn hq (isOpen_rect _ _ _ _) (convex_rect _ _ _ _).isPreconnected
      (fun u hu => hHnat u (hRs hu)) (fun u hu => hG₀ u (hR0 hu)) hyI
      (frequently_of_eventually_real ?_)
    filter_upwards [hloc] with r hr
    simp only [zero_add] at hr
    rw [hr]
    show G ((σ : ℂ) * (y * I + (r : ℂ) - y * I)) = G ((σ * r : ℝ) : ℂ)
    congr 1; push_cast; ring
  · -- every bi-infinite trajectory through `G₀(iy)` runs along `H`
    intro c hc hc0
    have hTube' : s26v_a_IsTube q T p ρ G := ⟨hρ, hG0, hGnat, hinj⟩
    have hE : G 0 ∉ s26v_E q := by rw [hG0]; exact hgood
    have h0re : (0 : ℂ).re ∈ Ioo (-T - 2 * ρ) (T + 2 * ρ) := by
      simp only [zero_re, mem_Ioo]; constructor <;> linarith
    have h0im : (0 : ℂ).im ∈ Ioo (-(2 * ρ)) (2 * ρ) := by
      simp only [zero_im, mem_Ioo]; constructor <;> linarith
    obtain ⟨htr, htr0⟩ := s26v_traj_spec hgood
    have hcu := s26v_traj_unique hq htr hc (by rw [htr0, hc0])
    have htube := s26v_a_tube_traj hq hTube' h0re h0im hE
    rw [hG0] at htube
    have key : ∀ e : ℝ, (e = 1 ∨ e = -1) → (∀ t ∈ Ioo (-T) T, c t = G ((e * t : ℝ) : ℂ)) →
        ∃ σ' : ℝ, (σ' = 1 ∨ σ' = -1) ∧
          ∀ t ∈ Ioo (-T) T, c t = H (y * I + ((σ' * t : ℝ) : ℂ)) := by
      intro e he hct
      refine ⟨σ * e, ?_, fun t ht => ?_⟩
      · rcases hσ with rfl | rfl <;> rcases he with rfl | rfl <;> norm_num
      · rw [hct t ht, ← hHG (e * t)]
        congr 2; push_cast; ring
    rcases htube with h1 | h1 <;> rcases hcu with h2 | h2
    · refine key 1 (Or.inl rfl) fun t ht => ?_
      rw [h2 t, h1 t ⟨by simp; linarith [ht.1], by simp; linarith [ht.2]⟩]; simp
    · refine key (-1) (Or.inr rfl) fun t ht => ?_
      rw [h2 t, h1 (-t) ⟨by simp; linarith [ht.2], by simp; linarith [ht.1]⟩]; simp
    · refine key (-1) (Or.inr rfl) fun t ht => ?_
      rw [h2 t, h1 t ⟨by simp; linarith [ht.1], by simp; linarith [ht.2]⟩]; simp
    · refine key 1 (Or.inl rfl) fun t ht => ?_
      rw [h2 t, h1 (-t) ⟨by simp; linarith [ht.2], by simp; linarith [ht.1]⟩]; simp

/-- **Step B: normalised tubes agree on overlaps.** Both agree with `G₀` near the transversal, so
they agree on the (connected) overlap of their rectangles. -/
theorem normalized_tube_agree {q : Y → ℂ → ℂ} (hq : IsHolQuadDiff q) {G₀ : ℂ → Y} {δ T : ℝ}
    (hδ : 0 < δ) (hT : 0 < T) {y₁ y₂ ε₁ ε₂ : ℝ} {H₁ H₂ : ℂ → Y}
    (hH₁ : ∀ u ∈ rect (-T) T (y₁ - ε₁) (y₁ + ε₁), s26v_a_IsNatAt q H₁ u)
    (hH₂ : ∀ u ∈ rect (-T) T (y₂ - ε₂) (y₂ + ε₂), s26v_a_IsNatAt q H₂ u)
    (he₁ : EqOn H₁ G₀ (rect (-min T δ) (min T δ) (y₁ - ε₁) (y₁ + ε₁)))
    (he₂ : EqOn H₂ G₀ (rect (-min T δ) (min T δ) (y₂ - ε₂) (y₂ + ε₂))) :
    EqOn H₁ H₂ (rect (-T) T (y₁ - ε₁) (y₁ + ε₁) ∩ rect (-T) T (y₂ - ε₂) (y₂ + ε₂)) := by
  intro u hu
  set lo := max (y₁ - ε₁) (y₂ - ε₂) with hlo
  set hi := min (y₁ + ε₁) (y₂ + ε₂) with hhi
  have hO : rect (-T) T lo hi =
      rect (-T) T (y₁ - ε₁) (y₁ + ε₁) ∩ rect (-T) T (y₂ - ε₂) (y₂ + ε₂) := by
    ext v
    simp only [rect, mem_ofPred_eq, mem_inter_iff, mem_Ioo, hlo, hhi, max_lt_iff, lt_min_iff]
    tauto
  have hlohi : lo < hi := by
    have h1 := hu.1.2; have h2 := hu.2.2
    exact lt_of_lt_of_le (max_lt h1.1 h2.1) (le_min h1.2.le h2.2.le) |>.trans_le le_rfl
      |> fun h => by
        rw [hlo, hhi]
        exact lt_min (max_lt (by linarith [h1.1, h1.2]) (by linarith [h2.1, h1.2]))
          (max_lt (by linarith [h1.1, h2.2]) (by linarith [h2.1, h2.2]))
  set m := min T δ with hm
  have hm0 : 0 < m := lt_min hT hδ
  set u₀ : ℂ := ((lo + hi) / 2 : ℝ) * I with hu₀
  have hsmall : rect (-m) m lo hi ⊆ rect (-m) m (y₁ - ε₁) (y₁ + ε₁) ∩
      rect (-m) m (y₂ - ε₂) (y₂ + ε₂) := fun v hv =>
    ⟨⟨hv.1, lt_of_le_of_lt (le_max_left _ _) hv.2.1, lt_of_lt_of_le hv.2.2 (min_le_left _ _)⟩,
      ⟨hv.1, lt_of_le_of_lt (le_max_right _ _) hv.2.1, lt_of_lt_of_le hv.2.2 (min_le_right _ _)⟩⟩
  have hu₀s : u₀ ∈ rect (-m) m lo hi := by
    refine ⟨?_, ?_⟩ <;> simp [hu₀, hm0]; constructor <;> linarith
  have hu₀O : u₀ ∈ rect (-T) T lo hi := by
    refine ⟨?_, hu₀s.2⟩
    simp [hu₀, hT]
  have hev : ∀ᶠ v in 𝓝 u₀, H₁ v = H₂ v := by
    filter_upwards [(isOpen_rect _ _ _ _).mem_nhds hu₀s] with v hv
    rw [he₁ (hsmall hv).1, he₂ (hsmall hv).2]
  have hfr : ∃ᶠ v in 𝓝[≠] u₀, H₁ v = H₂ v :=
    (hev.filter_mono nhdsWithin_le_nhds).frequently
  have h := s26v_a_natAt_eqOn hq (isOpen_rect _ _ _ _) (convex_rect _ _ _ _).isPreconnected
    (fun v hv => hH₁ v (hO ▸ hv).1) (fun v hv => hH₂ v (hO ▸ hv).2) hu₀O hfr
  exact h (hO ▸ hu)

/-- **The glued flow map (steps C, D).** For a natural map `G₀` through the transversal
`t = 0, |y| < ρ₀` and a time `T > 0`, there is a map `F`, natural on an open
`O ⊆ (-T, T) × i(-ρ₀, ρ₀)`, such that every bi-infinite trajectory through a good transversal
point `G₀(iy)` runs along `t ↦ F(iy ± t)` inside `O` for `|t| < T`. -/
theorem exists_flowMap {q : Y → ℂ → ℂ} (hq : IsHolQuadDiff q) {G₀ : ℂ → Y} {δ ρ₀ : ℝ}
    (hδ : 0 < δ) (hG₀ : ∀ u ∈ rect (-δ) δ (-ρ₀) ρ₀, s26v_a_IsNatAt q G₀ u) {T : ℝ}
    (hT : 0 < T) :
    ∃ (F : ℂ → Y) (O : Set ℂ), IsOpen O ∧ O ⊆ rect (-T) T (-ρ₀) ρ₀ ∧
      (∀ u ∈ O, s26v_a_IsNatAt q F u) ∧
      ∀ y : ℝ, |y| < ρ₀ → G₀ (y * I) ∉ s26v_E q → ∀ c : C(ℝ, Y), s26v_IsTraj q c →
        c 0 = G₀ (y * I) → ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
          ∀ t ∈ Ioo (-T) T, y * I + ((σ * t : ℝ) : ℂ) ∈ O ∧
            c t = F (y * I + ((σ * t : ℝ) : ℂ)) := by
  classical
  set good : ℝ → Prop := fun y => |y| < ρ₀ ∧ G₀ (y * I) ∉ s26v_E q with hgood
  have hA : ∀ y, good y → ∃ ε > 0, ∃ H : ℂ → Y,
      (∀ u ∈ rect (-T) T (y - ε) (y + ε), s26v_a_IsNatAt q H u) ∧
      -ρ₀ < y - ε ∧ y + ε < ρ₀ ∧ EqOn H G₀ (rect (-min T δ) (min T δ) (y - ε) (y + ε)) ∧
      ∀ c : C(ℝ, Y), s26v_IsTraj q c → c 0 = G₀ (y * I) →
        ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ t ∈ Ioo (-T) T, c t = H (y * I + ((σ * t : ℝ) : ℂ)) :=
    fun y hy => exists_normalized_tube hq hδ hG₀ hT hy.1 hy.2
  have : Nonempty Y := ⟨G₀ 0⟩
  choose! ε hε H hHnat hlo hhi hEq hcov using hA
  set R : ℝ → Set ℂ := fun y => rect (-T) T (y - ε y) (y + ε y) with hR
  set O : Set ℂ := ⋃ y ∈ {y | good y}, R y with hOdef
  set F : ℂ → Y := fun u =>
    if h : ∃ y, good y ∧ u ∈ R y then H (Classical.choose h) u else G₀ u with hFdef
  have hF : ∀ y, good y → ∀ u ∈ R y, F u = H y u := by
    intro y hy u hu
    have h : ∃ y, good y ∧ u ∈ R y := ⟨y, hy, hu⟩
    show (if h : ∃ y, good y ∧ u ∈ R y then H (Classical.choose h) u else G₀ u) = H y u
    split_ifs
    obtain ⟨hy', hu'⟩ := Classical.choose_spec h
    exact normalized_tube_agree hq hδ hT (hHnat _ hy') (hHnat y hy) (hEq _ hy') (hEq y hy)
      ⟨hu', hu⟩
  refine ⟨F, O, isOpen_biUnion fun y _ => isOpen_rect _ _ _ _, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨y, hy, huy⟩ := mem_iUnion₂.1 hu
    exact ⟨huy.1, by linarith [huy.2.1, hlo y hy], by linarith [huy.2.2, hhi y hy]⟩
  · intro u hu
    obtain ⟨y, hy, huy⟩ := mem_iUnion₂.1 hu
    refine s26v_a_natAt_congr (hHnat y hy u huy) ?_
    filter_upwards [(isOpen_rect _ _ _ _).mem_nhds huy] with v hv
    exact (hF y hy v hv).symm
  · intro y hy hyE c hc hc0
    obtain ⟨σ, hσ, hct⟩ := hcov y ⟨hy, hyE⟩ c hc hc0
    refine ⟨σ, hσ, fun t ht => ?_⟩
    have hmem : y * I + ((σ * t : ℝ) : ℂ) ∈ R y := by
      have hst : |σ * t| < T := by
        rcases hσ with rfl | rfl <;> simp only [one_mul, neg_one_mul, abs_neg] <;>
          exact abs_lt.2 ht
      refine ⟨?_, ?_⟩
      · simpa using abs_lt.1 hst
      · simp only [add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero,
          add_zero, mem_Ioo]
        exact ⟨by linarith [hε y ⟨hy, hyE⟩], by linarith [hε y ⟨hy, hyE⟩]⟩
    exact ⟨mem_iUnion₂.2 ⟨y, ⟨hy, hyE⟩, hmem⟩, by rw [hct t ht, hF y ⟨hy, hyE⟩ _ hmem]⟩

end Thurston
