module

public import Thurston.Cylinder.CriticalSet
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section

/-! # Leaves through flow boxes (Stage 5.2, step 3d, first part)

Step 3d is the leaf alternative. A loop following a regular leaf either contracts along it or
winds around a periodic leaf. This file proves the local input.

* `s26v_IsFlowBox.restrict_ball`, `exists_ball_flowBox`: flow boxes whose image is a ball, so that
  the plaques `Im Z = const` are segments.
* `traj_plaque`: a bi-infinite trajectory through a point of such a box runs through the whole
  plaque of that point, at unit speed and in a fixed direction `σ = ±1`. That is,
  `Z (c (t₀ + σ r)) = Z (c t₀) + r` whenever `Z (c t₀) + r ∈ Z(B)`.

With Li–Zhong's convention these are *horizontal* trajectories of `q` (`q c'² = 1`). The vertical
trajectories of `q` are the horizontal trajectories of `-q`.
-/

open Set Filter Topology MeasureTheory LiZhongQC Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

universe u

variable {S₀ : Type u} [TopologicalSpace S₀] [ChartedSpace ℂ S₀]

/-- Restricting a flow box to the preimage of a ball inside its image. -/
theorem s26v_IsFlowBox.restrict_ball {q : S₀ → ℂ → ℂ} {B : Set S₀} {Z : S₀ → ℂ}
    (hB : s26v_IsFlowBox q B Z) {w : ℂ} {r : ℝ} (hr : ball w r ⊆ Z '' B) :
    s26v_IsFlowBox q (B ∩ Z ⁻¹' ball w r) Z ∧ Z '' (B ∩ Z ⁻¹' ball w r) = ball w r := by
  unfold s26v_IsFlowBox at hB ⊢
  obtain ⟨hBo, hZc, hZi, hZo, hD⟩ := hB
  have himg : Z '' (B ∩ Z ⁻¹' ball w r) = ball w r := by
    rw [image_inter_preimage, inter_eq_right.2 hr]
  exact ⟨⟨hZc.isOpen_inter_preimage hBo isOpen_ball, hZc.mono inter_subset_left,
    hZi.mono inter_subset_left, by rw [himg]; exact isOpen_ball, fun y hy => hD y hy.1⟩, himg⟩

/-- **Ball flow boxes.** Every regular point has, inside any neighbourhood, a flow box whose image
is a ball centred at `Z p`. -/
theorem exists_ball_flowBox [IsManifold 𝓘(ℂ) ω S₀] {q : S₀ → ℂ → ℂ} (hq : IsHolQuadDiff q)
    {p : S₀} (hp : q p (chartAt ℂ p p) ≠ 0) {W : Set S₀} (hW : W ∈ 𝓝 p) :
    ∃ (B : Set S₀) (Z : S₀ → ℂ) (r : ℝ), p ∈ B ∧ B ⊆ W ∧ 0 < r ∧ s26v_IsFlowBox q B Z ∧
      Z '' B = ball (Z p) r := by
  obtain ⟨B, Z, hpB, hBW, hB⟩ := s26v_exists_flowBox hq hp hW
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hB.2.2.2.1 (Z p) ⟨p, hpB, rfl⟩
  obtain ⟨hB', himg⟩ := s26v_IsFlowBox.restrict_ball hB hball
  exact ⟨B ∩ Z ⁻¹' ball (Z p) r, Z, r, ⟨hpB, mem_ball_self hr⟩, inter_subset_left.trans hBW, hr,
    hB', himg⟩

/-- **A trajectory runs through the whole plaque.** In a flow box with convex image, a bi-infinite
unit-speed trajectory `c` through `c t₀ ∈ B` satisfies `Z (c (t₀ + σ r)) = Z (c t₀) + r` for every
real `r` with `Z (c t₀) + r ∈ Z(B)`, for one sign `σ`. -/
theorem traj_plaque [T2Space S₀] [IsManifold 𝓘(ℂ) ω S₀] {q : S₀ → ℂ → ℂ} (hq : IsHolQuadDiff q)
    {B : Set S₀} {Z : S₀ → ℂ} (hB : s26v_IsFlowBox q B Z) (hconv : Convex ℝ (Z '' B))
    {c : ℝ → S₀} (hc : ∀ t, s26v_IsTrajAt q c t) {t₀ : ℝ} (hct : c t₀ ∈ B) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ r : ℝ, Z (c t₀) + (r : ℂ) ∈ Z '' B →
      c (t₀ + σ * r) ∈ B ∧ Z (c (t₀ + σ * r)) = Z (c t₀) + (r : ℂ) := by
  set w := Z (c t₀) with hw
  -- the sign: the derivative of `Z ∘ c` at `t₀`
  obtain ⟨σ, hσ, hderiv⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      HasDerivAt (fun s => Z (c s)) (σ : ℂ) t₀ := by
    rcases s26v_flowBox_deriv hB (hc t₀) hct with h | h
    · exact ⟨1, Or.inl rfl, by simpa using h⟩
    · exact ⟨-1, Or.inr rfl, by simpa using h⟩
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  refine ⟨σ, hσ, fun r hr => ?_⟩
  -- the set of admissible times is open and convex
  set J : Set ℝ := {s | w + (s : ℂ) ∈ Z '' B} with hJ
  have hJo : IsOpen J :=
    hB.2.2.2.1.preimage (continuous_const.add Complex.continuous_ofReal)
  have hJc : Convex ℝ J := by
    intro x hx y hy a b ha hb hab
    show w + ((a * x + b * y : ℝ) : ℂ) ∈ Z '' B
    have hab' : (a : ℂ) + b = 1 := by exact_mod_cast hab
    have e : w + ((a * x + b * y : ℝ) : ℂ) = a • (w + (x : ℂ)) + b • (w + (y : ℂ)) := by
      simp only [Complex.real_smul]; push_cast
      linear_combination (-w) * hab'
    rw [e]; exact hconv hx hy ha hb hab
  have h0J : (0 : ℝ) ∈ J := by
    show w + ((0 : ℝ) : ℂ) ∈ Z '' B
    simpa using mem_image_of_mem Z hct
  have hrJ : r ∈ J := hr
  -- an open interval `(a, b) ⊆ J` around `0` and `r`
  obtain ⟨ε₀, hε₀, hb0⟩ := Metric.isOpen_iff.1 hJo 0 h0J
  obtain ⟨ε₁, hε₁, hbr⟩ := Metric.isOpen_iff.1 hJo r hrJ
  set ε := min ε₀ ε₁ with hε
  have hεpos : 0 < ε := lt_min hε₀ hε₁
  set a := min 0 r - ε / 2 with ha
  set b := max 0 r + ε / 2 with hb
  have haJ : a ∈ J := by
    rcases le_total 0 r with h | h
    · refine hb0 ?_
      rw [mem_ball, Real.dist_eq, ha, min_eq_left h]
      rw [abs_lt]; constructor <;> linarith [min_le_left ε₀ ε₁]
    · refine hbr ?_
      rw [mem_ball, Real.dist_eq, ha, min_eq_right h]
      rw [abs_lt]; constructor <;> linarith [min_le_right ε₀ ε₁]
  have hbJ : b ∈ J := by
    rcases le_total 0 r with h | h
    · refine hbr ?_
      rw [mem_ball, Real.dist_eq, hb, max_eq_right h]
      rw [abs_lt]; constructor <;> linarith [min_le_right ε₀ ε₁]
    · refine hb0 ?_
      rw [mem_ball, Real.dist_eq, hb, max_eq_left h]
      rw [abs_lt]; constructor <;> linarith [min_le_left ε₀ ε₁]
  have hIoo : Ioo a b ⊆ J := fun s hs =>
    hJc.ordConnected.out haJ hbJ ⟨hs.1.le, hs.2.le⟩
  have ha0 : a < 0 := by
    have := min_le_left (0 : ℝ) r; linarith
  have hb0' : 0 < b := by
    have := le_max_left (0 : ℝ) r; linarith
  have hra : r ∈ Ioo a b := by
    constructor
    · have := min_le_right (0 : ℝ) r; linarith
    · have := le_max_right (0 : ℝ) r; linarith
  -- the line through `c t₀` in the box
  obtain ⟨c', hc'0, hc'⟩ := s26v_flowBox_line hq hB hct ha0 hb0' fun s hs => hIoo hs
  -- local comparison of `c'` with `c`
  have hIoo0 : Ioo a b ∈ 𝓝 (0 : ℝ) := isOpen_Ioo.mem_nhds ⟨ha0, hb0'⟩
  obtain ⟨σ', hσ', hloc⟩ := s26v_a_local_unique hq (c := c) (c' := c') (t := t₀) (t' := 0)
    (Eventually.of_forall hc) (Filter.mem_of_superset hIoo0 fun s hs => (hc' s hs).2.2)
    (by rw [hc'0])
  -- `σ' = σ`: compare derivatives of `Z ∘ c'` at `0`
  have hσ'σ : σ' = σ := by
    have h1 : HasDerivAt (fun s => Z (c' s)) 1 0 := by
      have hlin : HasDerivAt (fun s : ℝ => w + (s : ℂ)) 1 0 := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add w
      refine hlin.congr_of_eventuallyEq ?_
      filter_upwards [hIoo0] with s hs
      exact (hc' s hs).2.1
    have h2 : HasDerivAt (fun s => Z (c' s)) ((σ : ℂ) * σ') 0 := by
      have haff : HasDerivAt (fun s : ℝ => t₀ + σ' * s) σ' 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul σ').const_add t₀
      have hderiv' : HasDerivAt (fun s => Z (c s)) (σ : ℂ) (t₀ + σ' * 0) := by simpa using hderiv
      have hcomp := hderiv'.scomp (0 : ℝ) haff
      refine HasDerivAt.congr_of_eventuallyEq (by convert hcomp using 1; simp [mul_comm]) ?_
      filter_upwards [hloc] with s hs
      simp only [zero_add] at hs
      simp [comp_apply, hs]
    have h3 := h1.unique h2
    have h4 : σ * σ' = 1 := by exact_mod_cast h3.symm
    rcases hσ with rfl | rfl <;> rcases hσ' with rfl | rfl <;> first | rfl | norm_num at h4
  rw [hσ'σ] at hloc
  -- `c' = c (t₀ + σ ·)` on `(a, b)`
  have htraj₂ : ∀ s ∈ Ioo a b, s26v_IsTrajAt q (fun s => c (σ * (s - (-σ * t₀)))) s :=
    fun s _ => s26v_a_trajAt_affine hσ (hc _)
  have hform : ∀ s, σ * (s - (-σ * t₀)) = t₀ + σ * s := fun s => by
    linear_combination t₀ * hσσ
  have heq := s26v_a_eqOn_of_eventuallyEq hq (c := c') (c' := fun s => c (σ * (s - (-σ * t₀))))
    isOpen_Ioo isPreconnected_Ioo (fun s hs => (hc' s hs).2.2) htraj₂ ⟨ha0, hb0'⟩
    (by
      filter_upwards [hloc] with s hs
      simp only [zero_add] at hs
      rw [hs, hform])
  have hr' := heq r hra
  simp only [hform] at hr'
  rw [← hr']
  exact ⟨(hc' r hra).1, (hc' r hra).2.1⟩

/-- **Local lift of a path in a plaque.** If `γ` stays on one plaque `Im Z = y₀` of a convex flow box
over a parameter set `U`, and `c t = γ x` with `x ∈ U`, then
`λ s = t + σ (Re Z(γ s) - Re Z(γ x))` is a continuous lift: `c ∘ λ = γ` on `U`. -/
theorem leaf_local_lift [T2Space S₀] [IsManifold 𝓘(ℂ) ω S₀] {q : S₀ → ℂ → ℂ}
    (hq : IsHolQuadDiff q) {B : Set S₀} {Z : S₀ → ℂ} (hB : s26v_IsFlowBox q B Z)
    (hconv : Convex ℝ (Z '' B)) {c : ℝ → S₀} (hc : ∀ t, s26v_IsTrajAt q c t) {γ : ℝ → S₀}
    {U : Set ℝ} (hγ : ContinuousOn γ U) (hUB : ∀ s ∈ U, γ s ∈ B) {y₀ : ℝ}
    (hIm : ∀ s ∈ U, (Z (γ s)).im = y₀) {x : ℝ} (hx : x ∈ U) {t : ℝ} (ht : c t = γ x) :
    ∃ l : ℝ → ℝ, ContinuousOn l U ∧ l x = t ∧ ∀ s ∈ U, c (l s) = γ s := by
  obtain ⟨σ, -, hpl⟩ := traj_plaque hq hB hconv hc (t₀ := t) (by rw [ht]; exact hUB x hx)
  have hZγ : ContinuousOn (fun s => Z (γ s)) U :=
    hB.2.1.comp hγ fun s hs => hUB s hs
  refine ⟨fun s => t + σ * ((Z (γ s)).re - (Z (γ x)).re), ?_, by simp, fun s hs => ?_⟩
  · exact continuousOn_const.add (continuousOn_const.mul
      ((Complex.continuous_re.comp_continuousOn hZγ).sub continuousOn_const))
  · set r := (Z (γ s)).re - (Z (γ x)).re with hr
    have hZs : Z (c t) + (r : ℂ) = Z (γ s) := by
      rw [ht]
      apply Complex.ext
      · simp [hr]
      · simp [hIm s hs, hIm x hx]
    obtain ⟨hmem, hZ⟩ := hpl r (by rw [hZs]; exact mem_image_of_mem Z (hUB s hs))
    rw [hZs] at hZ
    exact hB.2.2.1 hmem (hUB s hs) hZ

/-- `γ` is a **leaf path** of `q`: near every parameter it stays in one plaque `Im Z = const` of a
flow box with convex image. -/
def IsLeafPath (q : S₀ → ℂ → ℂ) (γ : ℝ → S₀) : Prop :=
  ∀ s, ∃ (B : Set S₀) (Z : S₀ → ℂ), s26v_IsFlowBox q B Z ∧ Convex ℝ (Z '' B) ∧
    ∀ᶠ s' in 𝓝 s, γ s' ∈ B ∧ (Z (γ s')).im = (Z (γ s)).im

/-- **Lifting a leaf path through a trajectory** on `[0, 1]`. If `c` is a bi-infinite trajectory
with `c t₀ = γ 0`, then there is a continuous `θ` with `θ 0 = t₀` and `c ∘ θ = γ` on `[0, 1]`.
The proof uses a Lebesgue number for the cover by plaque intervals and extends the lift over a
uniform grid. -/
theorem leaf_lift [T2Space S₀] [IsManifold 𝓘(ℂ) ω S₀] {q : S₀ → ℂ → ℂ} (hq : IsHolQuadDiff q)
    {γ : ℝ → S₀} (hγc : Continuous γ) (hγ : IsLeafPath q γ) {c : ℝ → S₀}
    (hc : ∀ t, s26v_IsTrajAt q c t) {t₀ : ℝ} (h0 : c t₀ = γ 0) :
    ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc 0 1) ∧ θ 0 = t₀ ∧ ∀ s ∈ Icc (0 : ℝ) 1, c (θ s) = γ s := by
  classical
  choose B Z hB hconv hev using hγ
  have hε : ∀ s, ∃ ε > 0, ball s ε ⊆ {s' | γ s' ∈ B s ∧ (Z s (γ s')).im = (Z s (γ s)).im} :=
    fun s => Metric.mem_nhds_iff.1 (hev s)
  choose ε hεpos hball using hε
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (s := Icc (0 : ℝ) 1)
    (c := fun i : ℝ => ball i (ε i)) isCompact_Icc (fun _ => isOpen_ball)
    fun x _ => mem_iUnion.2 ⟨x, mem_ball_self (hεpos x)⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  set N : ℝ := (n : ℝ) + 1 with hN
  have hNpos : 0 < N := by positivity
  have key : ∀ k : ℕ, k ≤ n + 1 → ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc 0 (k / N)) ∧ θ 0 = t₀ ∧
      ∀ s ∈ Icc (0 : ℝ) (k / N), c (θ s) = γ s := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ => t₀, continuousOn_const, rfl, fun s hs => ?_⟩
      have : s = 0 := by simp at hs; exact hs
      rw [this, h0]
    | succ k ih =>
      intro hk
      obtain ⟨θ, hθc, hθ0, hθ⟩ := ih (by omega)
      set x : ℝ := k / N with hx
      have hx0 : 0 ≤ x := by positivity
      have hx1 : x ≤ 1 := by
        rw [hx, div_le_one hNpos, hN]; exact_mod_cast (by omega : k ≤ n + 1)
      obtain ⟨i, hi⟩ := hleb x ⟨hx0, hx1⟩
      have hUB : ∀ s ∈ ball x δ, γ s ∈ B i := fun s hs => (hball i (hi hs)).1
      have hIm : ∀ s ∈ ball x δ, (Z i (γ s)).im = (Z i (γ i)).im := fun s hs =>
        (hball i (hi hs)).2
      obtain ⟨l, hlc, hlx, hl⟩ := leaf_local_lift hq (hB i) (hconv i) hc hγc.continuousOn hUB
        hIm (mem_ball_self hδ) (hθ x ⟨hx0, le_rfl⟩)
      have hstep : Icc x ((k + 1 : ℕ) / N) ⊆ ball x δ := by
        intro s hs
        rw [mem_ball, Real.dist_eq, abs_lt]
        have h1 : ((k + 1 : ℕ) : ℝ) / N - x = 1 / N := by
          rw [hx]; push_cast; field_simp; ring
        constructor <;> linarith [hs.1, hs.2]
      have hsplit : Icc (0 : ℝ) ((k + 1 : ℕ) / N) = Icc 0 x ∪ Icc x ((k + 1 : ℕ) / N) := by
        rw [Icc_union_Icc_eq_Icc hx0]
        rw [hx]; gcongr; linarith
      refine ⟨fun s => if s ≤ x then θ s else l s, ?_, by simp [hx0, hθ0], ?_⟩
      · rw [hsplit]
        refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
        · exact hθc.congr fun s hs => by simp [hs.2]
        · refine (hlc.mono hstep).congr fun s hs => ?_
          by_cases hsx : s ≤ x
          · have : s = x := le_antisymm hsx hs.1
            simp [this, hlx]
          · simp [hsx]
      · intro s hs
        rw [hsplit] at hs
        by_cases hsx : s ≤ x
        · simp only [hsx, ite_true]
          exact hθ s ⟨hs.elim (fun h => h.1) (fun h => hx0.trans h.1), hsx⟩
        · simp only [hsx, ite_false]
          have hs2 : s ∈ Icc x ((k + 1 : ℕ) / N) := hs.resolve_left fun h => hsx h.2
          exact hl s (hstep hs2)
  obtain ⟨θ, hθc, hθ0, hθ⟩ := key (n + 1) le_rfl
  have h1 : ((n + 1 : ℕ) : ℝ) / N = 1 := by rw [hN]; push_cast; exact div_self hNpos.ne'
  rw [h1] at hθc hθ
  exact ⟨θ, hθc, hθ0, hθ⟩

/-- **No fold-back.** A bi-infinite unit-speed trajectory never satisfies `c (T + u) = c (T - u)`
for all `u`: in a ball flow box at `c T`, `Z` moves in one direction at unit speed. -/
theorem traj_not_fold [T2Space S₀] [IsManifold 𝓘(ℂ) ω S₀] {q : S₀ → ℂ → ℂ}
    (hq : IsHolQuadDiff q) {c : ℝ → S₀} (hc : ∀ t, s26v_IsTrajAt q c t) (T : ℝ) :
    ¬ ∀ u, c (T + u) = c (T - u) := by
  intro hfold
  obtain ⟨B, Z, r, hTB, -, hr, hB, himg⟩ := exists_ball_flowBox hq (s26v_a_trajAt_regular (hc T))
    (univ_mem : univ ∈ 𝓝 (c T))
  have hconv : Convex ℝ (Z '' B) := by rw [himg]; exact convex_ball _ _
  obtain ⟨σ, hσ, hpl⟩ := traj_plaque hq hB hconv hc hTB
  set ρ := r / 2 with hρ
  have hρpos : 0 < ρ := by positivity
  have hmem : ∀ s : ℝ, |s| < r → Z (c T) + (s : ℂ) ∈ Z '' B := fun s hs => by
    rw [himg, mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]
    exact hs
  obtain ⟨hB1, hZ1⟩ := hpl ρ (hmem ρ (by rw [abs_of_pos hρpos]; linarith))
  obtain ⟨hB2, hZ2⟩ := hpl (-ρ) (hmem (-ρ) (by rw [abs_neg, abs_of_pos hρpos]; linarith))
  have h := hfold (σ * ρ)
  rw [show T - σ * ρ = T + σ * -ρ by ring] at h
  rw [h, hZ2] at hZ1
  have : ((ρ : ℝ) : ℂ) = ((-ρ : ℝ) : ℂ) := by linear_combination -hZ1
  have : ρ = -ρ := by exact_mod_cast this
  linarith

/-- **Periodicity.** If a bi-infinite trajectory returns to a point after time `D ≠ 0`, it is
periodic with period `D`. -/
theorem traj_periodic_of_eq [T2Space S₀] [IsManifold 𝓘(ℂ) ω S₀] {q : S₀ → ℂ → ℂ}
    (hq : IsHolQuadDiff q) {c : C(ℝ, S₀)} (hc : s26v_IsTraj q c) {a D : ℝ}
    (h : c (a + D) = c a) : ∀ t, c (t + D) = c t := by
  set c₁ : C(ℝ, S₀) := c.comp ⟨fun s => s + a, by fun_prop⟩ with hc₁
  set c₂ : C(ℝ, S₀) := c.comp ⟨fun s => s + (a + D), by fun_prop⟩ with hc₂
  have h₁ : s26v_IsTraj q c₁ := fun s => s26v_trajAt_shift (c := c) (hc (s + a))
  have h₂ : s26v_IsTraj q c₂ := fun s => s26v_trajAt_shift (c := c) (hc (s + (a + D)))
  have h0 : c₁ 0 = c₂ 0 := by simp [hc₁, hc₂, h]
  rcases s26v_traj_unique hq h₁ h₂ h0 with hh | hh
  · intro t
    have := hh (t - a)
    simp only [hc₁, hc₂, ContinuousMap.comp_apply, ContinuousMap.coe_mk] at this
    rw [show t - a + (a + D) = t + D by ring, show t - a + a = t by ring] at this
    exact this
  · exfalso
    refine traj_not_fold hq (fun t => hc t) (a + D / 2) fun u => ?_
    have := hh (u - D / 2)
    simp only [hc₁, hc₂, ContinuousMap.comp_apply, ContinuousMap.coe_mk] at this
    rw [show u - D / 2 + (a + D) = a + D / 2 + u by ring,
      show -(u - D / 2) + a = a + D / 2 - u by ring] at this
    exact this

/-- **The leaf alternative (step 3d).** Let `γ` be a closed leaf path (`γ 1 = γ 0`) and `c` a
bi-infinite trajectory through `γ 0`. Then `γ` lifts to `θ` on `[0, 1]`, and either
* `θ 1 = θ 0`, and `γ` contracts along the leaf through `H u s = c ((1 - u) θ s + u θ 0)`, or
* `c` is periodic with period `θ 1 - θ 0 ≠ 0`, so `γ` winds around a periodic leaf. -/
theorem leaf_loop_dichotomy [T2Space S₀] [IsManifold 𝓘(ℂ) ω S₀] {q : S₀ → ℂ → ℂ}
    (hq : IsHolQuadDiff q) {γ : ℝ → S₀} (hγc : Continuous γ) (hγ : IsLeafPath q γ)
    (hloop : γ 1 = γ 0) {c : C(ℝ, S₀)} (hc : s26v_IsTraj q c) {t₀ : ℝ} (h0 : c t₀ = γ 0) :
    ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc 0 1) ∧ θ 0 = t₀ ∧ (∀ s ∈ Icc (0 : ℝ) 1, c (θ s) = γ s) ∧
      ((θ 1 = θ 0 ∧ ContinuousOn (fun p : ℝ × ℝ => c ((1 - p.1) * θ p.2 + p.1 * θ 0))
          (Icc 0 1 ×ˢ Icc 0 1)) ∨
        (θ 1 ≠ θ 0 ∧ ∀ t, c (t + (θ 1 - θ 0)) = c t)) := by
  obtain ⟨θ, hθc, hθ0, hθ⟩ := leaf_lift hq hγc hγ (fun t => hc t) h0
  refine ⟨θ, hθc, hθ0, hθ, ?_⟩
  by_cases hD : θ 1 = θ 0
  · refine Or.inl ⟨hD, ?_⟩
    refine c.continuous.comp_continuousOn ?_
    refine ((continuousOn_const.sub continuous_fst.continuousOn).mul
      (hθc.comp continuous_snd.continuousOn fun p (hp : p ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) => hp.2)).add
      (continuous_fst.continuousOn.mul continuousOn_const)
  · refine Or.inr ⟨hD, traj_periodic_of_eq hq hc (a := θ 0) ?_⟩
    rw [show θ 0 + (θ 1 - θ 0) = θ 1 by ring, hθ 1 ⟨zero_le_one, le_rfl⟩,
      hθ 0 ⟨le_rfl, zero_le_one⟩, hloop]

open unitInterval in
/-- **The leaf alternative, homotopy form.** A closed leaf path `γ : C(I, S₀)` is homotopic
relative to its endpoints to the leaf loop `s ↦ c (t₀ + s D)`. Either `D = 0` (the loop is
constant: `γ` contracts along the leaf) or `c` is periodic with period `D ≠ 0`. This form lifts
through covering maps (Mathlib `IsCoveringMap.homotopicRel_iff_comp`). -/
theorem leaf_loop_homotopicRel [T2Space S₀] [IsManifold 𝓘(ℂ) ω S₀] {q : S₀ → ℂ → ℂ}
    (hq : IsHolQuadDiff q) {γ : C(I, S₀)}
    (hγ : IsLeafPath q fun s => γ (projIcc 0 1 zero_le_one s)) (hloop : γ 1 = γ 0)
    {c : C(ℝ, S₀)} (hc : s26v_IsTraj q c) {t₀ : ℝ} (h0 : c t₀ = γ 0) :
    ∃ D : ℝ, (D = 0 ∨ (D ≠ 0 ∧ ∀ t, c (t + D) = c t)) ∧
      γ.HomotopicRel ⟨fun s : I => c (t₀ + (s : ℝ) * D), by fun_prop⟩ {0, 1} := by
  set γ' : ℝ → S₀ := fun s => γ (projIcc 0 1 zero_le_one s) with hγ'
  have hγ'c : Continuous γ' := γ.continuous.comp continuous_projIcc
  have hγ'0 : γ' 0 = γ 0 := by simp [hγ']
  have hγ'1 : γ' 1 = γ 1 := by simp [hγ']
  have hγ'I : ∀ s : I, γ' s = γ s := fun s => by simp [hγ', projIcc_val]
  obtain ⟨θ, hθc, hθ0, hθ, halt⟩ := leaf_loop_dichotomy hq hγ'c hγ (by rw [hγ'0, hγ'1, hloop])
    hc (by rw [h0, hγ'0])
  set D := θ 1 - θ 0 with hD
  refine ⟨D, ?_, ?_⟩
  · rcases halt with ⟨h, -⟩ | ⟨h, hper⟩
    · left; rw [hD, h, sub_self]
    · exact Or.inr ⟨sub_ne_zero.2 h, hper⟩
  · have hθI : Continuous fun s : I => θ s :=
      hθc.comp_continuous continuous_subtype_val fun s => s.2
    have hθ1 : θ 1 = t₀ + D := by rw [hD, hθ0]; ring
    refine ⟨{ toFun := fun p : I × I => c ((1 - (p.1 : ℝ)) * θ p.2 + (p.1 : ℝ) * (t₀ + (p.2 : ℝ) * D))
              continuous_toFun := c.continuous.comp
                (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
                  (hθI.comp continuous_snd)).add ((continuous_subtype_val.comp continuous_fst).mul
                  (continuous_const.add ((continuous_subtype_val.comp continuous_snd).mul
                    continuous_const))))
              map_zero_left := fun s => ?_
              map_one_left := fun s => ?_
              prop' := fun u x hx => ?_ }⟩
    · simp only [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
      rw [hθ s s.2, hγ'I]
    · simp
    · simp only [ContinuousMap.coe_mk]
      rcases hx with rfl | rfl
      · simp only [Set.Icc.coe_zero, zero_mul, add_zero, hθ0]
        rw [← h0]; congr 1; ring
      · simp only [Set.Icc.coe_one, one_mul, ← hθ1]
        rw [show (1 - (u : ℝ)) * θ 1 + u * θ 1 = θ 1 by ring, hθ 1 ⟨zero_le_one, le_rfl⟩, hγ'1]

section Lift

open unitInterval

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

/-- **Lifting a homotopy rel endpoints through a covering.** If `p ∘ γ` is homotopic rel `{0,1}`
to `δ`, then `γ` is homotopic rel `{0,1}` to the lift of `δ` starting at `γ 0`. -/
theorem homotopicRel_liftPath_of_comp (cov : IsCoveringMap p) {γ : C(I, E)} {δ : C(I, X)}
    (h : (ContinuousMap.comp ⟨p, cov.continuous⟩ γ).HomotopicRel δ {0, 1})
    (hδ : δ 0 = p (γ 0)) : γ.HomotopicRel (cov.liftPath δ (γ 0) hδ) {0, 1} := by
  have hγ : γ = cov.liftPath (ContinuousMap.comp ⟨p, cov.continuous⟩ γ) (γ 0) rfl :=
    (cov.eq_liftPath_iff' _).2 ⟨rfl, rfl⟩
  have := cov.homotopicRel_liftPath h (γ 0) rfl hδ
  rwa [← hγ] at this

variable [ChartedSpace ℂ X] [T2Space X] [IsManifold 𝓘(ℂ) ω X]

/-- **The leaf alternative upstairs (step 3d).** Let `p : E → X` be a covering of a Riemann surface,
`γ` a loop in `E` whose projection is a closed leaf path of `q`, and `c` a bi-infinite trajectory
through `p (γ 0)`. Then for some `D`, `γ` is homotopic rel `{0,1}` to the lift through `γ 0` of the
leaf loop `s ↦ c (t₀ + s D)`. Either `D = 0`, so the lift is constant and `γ` is null-homotopic
in `E`, or `c` is periodic with period `D ≠ 0`. -/
theorem leaf_loop_lift {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q) (cov : IsCoveringMap p)
    {γ : C(I, E)} (hloop : γ 1 = γ 0)
    (hγ : IsLeafPath q fun s => p (γ (projIcc 0 1 zero_le_one s)))
    {c : C(ℝ, X)} (hc : s26v_IsTraj q c) {t₀ : ℝ} (h0 : c t₀ = p (γ 0)) :
    ∃ D : ℝ, ∃ hδ : c (t₀ + ((0 : I) : ℝ) * D) = p (γ 0),
      (D = 0 ∨ (D ≠ 0 ∧ ∀ t, c (t + D) = c t)) ∧
      γ.HomotopicRel (cov.liftPath ⟨fun s : I => c (t₀ + (s : ℝ) * D), by fun_prop⟩ (γ 0) hδ)
        {0, 1} := by
  obtain ⟨D, hD, hh⟩ := leaf_loop_homotopicRel hq (γ := ContinuousMap.comp ⟨p, cov.continuous⟩ γ)
    hγ (by simp [hloop]) hc h0
  have hδ : c (t₀ + ((0 : I) : ℝ) * D) = p (γ 0) := by simpa using h0
  exact ⟨D, hδ, hD, homotopicRel_liftPath_of_comp cov hh hδ⟩

omit [ChartedSpace ℂ X] [T2Space X] [IsManifold 𝓘(ℂ) ω X] in
/-- In the contracting case, the loop is null-homotopic upstairs. -/
theorem leaf_loop_lift_const (cov : IsCoveringMap p) {γ : C(I, E)}
    {c : C(ℝ, X)} {t₀ : ℝ}
    (hδ : c (t₀ + ((0 : I) : ℝ) * 0) = p (γ 0))
    (h : γ.HomotopicRel (cov.liftPath ⟨fun s : I => c (t₀ + (s : ℝ) * 0), by fun_prop⟩ (γ 0) hδ)
      {0, 1}) :
    γ.HomotopicRel (ContinuousMap.const I (γ 0)) {0, 1} := by
  have hδ' : c t₀ = p (γ 0) := by simpa using hδ
  have hlift : cov.liftPath ⟨fun s : I => c (t₀ + (s : ℝ) * 0), by fun_prop⟩ (γ 0) hδ =
      ContinuousMap.const I (γ 0) :=
    ((cov.eq_liftPath_iff' (Γ := ContinuousMap.const I (γ 0)) hδ).2 ⟨funext fun s => by
      simp only [comp_apply, ContinuousMap.const_apply, ContinuousMap.coe_mk, mul_zero, add_zero]
      exact hδ'.symm, rfl⟩).symm
  rwa [hlift] at h

end Lift

end Thurston
