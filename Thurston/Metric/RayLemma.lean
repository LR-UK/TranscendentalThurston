module

public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Sequences
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-! # Drach's ray lemma, with the geometric inputs as hypotheses (`lem:ray`)

**Setting.**
- `T` is a metric space (Teichmüller space) with a nonexpanding `σ` and base point `o`.
- `M` is a space (measured foliations) with a continuous "norm" `N : T → M → ℝ`; for Teichmüller
  space `N_X(F) = Mod_X(F)^{-1/2}`.
- `Q` is a compact space (unit-area differentials at `o`) parametrising geodesic rays `ray q`
  from `o`, and `vert q ∈ M` is the vertical foliation of `q`.

**Inputs** (the geometric facts of `eq:distance-duality` and §2 of
`docs/STAGE3-TEICHMULLER-ROADMAP.md`):
- `hlip`: `N_Y(F) ≤ e^{d(X,Y)} N_X(F)`, by QC distortion of moduli;
- `hmax`: the maximum is attained, `N_X(U) = c` and `N_Y(U) = c e^{d(X,Y)}` (the horizontal
  foliation of the extremal segment);
- `hcpt`: `{N_o ≤ 1}` is compact;
- `hgeod`, `hsurj`: rays are geodesics, and every point lies on one;
- `hvert`: `N_{ray q s}(vert q) = e^{-s}`;
- `hdecay`: the finite-dimensional uniformity `eq:ray-fd`. Along a fixed ray, foliations with
  `sup_s e^s N_{X_s}(H) < ∞` satisfy `N_{X_s}(H) ≤ B e^{-s} N_o(H)` with one `B`.

**Theorem** (`exists_ray_bound`). If the orbit of `o` is unbounded, there are `q` and `B` with
`N_{σ^k X_t}(vert q) ≤ B e^{-t}` for all `t ≥ 0` and all `k`. This is `eq:ray-bound` with
`c = B^{-2}`.

**Proof.** We follow the manuscript (Drach, Lemma 2.2).
- Take record times `n_j` with `R_j = d(o, x_{n_j}) → ∞` and a convergent subsequence of the
  initial directions `q_j → q`.
- For fixed `t`, `k`, take maximisers `U_j` from `x_{n_j - k}` to `X_t` scaled to
  `N_{x_{n_j-k}}(U_j) = e^{-R_j}`, and a limit `U`. The record property gives `N_o(U_j) ≤ 1`.
- Nonexpansion gives `N_{X_s}(U) ≤ e^{kδ - s}`, so `hdecay` gives `N_{X_t}(U) ≤ B e^{-t}`.
- Finally `N_{σ^k X_t}(vert q_j) ≤ N_{X_t}(U_j)`. Pass to the limit.
-/

open Set Filter Topology Metric

namespace Thurston

section Iterate

variable {T : Type*} [MetricSpace T] {σ : T → T}

theorem dist_iterate_le (hσ : ∀ x y, dist (σ x) (σ y) ≤ dist x y) (m : ℕ) (x y : T) :
    dist (σ^[m] x) (σ^[m] y) ≤ dist x y := by
  induction m generalizing x y with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact (ih _ _).trans (hσ x y)

theorem dist_iterate_self_le (hσ : ∀ x y, dist (σ x) (σ y) ≤ dist x y) (k : ℕ) (o : T) :
    dist (σ^[k] o) o ≤ k * dist (σ o) o := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc dist (σ^[k + 1] o) o ≤ dist (σ^[k + 1] o) (σ^[k] o) + dist (σ^[k] o) o :=
          dist_triangle _ _ _
      _ ≤ dist (σ o) o + k * dist (σ o) o := by
          refine add_le_add ?_ ih
          rw [Function.iterate_succ_apply]
          exact dist_iterate_le hσ k _ _
      _ = (k + 1 : ℕ) * dist (σ o) o := by push_cast; ring

end Iterate

/-- **Drach's ray lemma** (`lem:ray`), with the geometric inputs as hypotheses. -/
theorem exists_ray_bound {T M Q : Type*} [MetricSpace T] [TopologicalSpace M]
    [FirstCountableTopology M] [TopologicalSpace Q] [CompactSpace Q] [FirstCountableTopology Q]
    (σ : T → T) (hσ : ∀ x y, dist (σ x) (σ y) ≤ dist x y) (o : T)
    (horb : ¬ Bornology.IsBounded (range fun n => σ^[n] o))
    (N : T → M → ℝ) (hN : Continuous fun p : T × M => N p.1 p.2)
    (hlip : ∀ X Y F, N Y F ≤ Real.exp (dist X Y) * N X F)
    (hmax : ∀ X Y (c : ℝ), 0 < c → ∃ U, N X U = c ∧ N Y U = c * Real.exp (dist X Y))
    (hcpt : IsCompact {F | N o F ≤ 1})
    (ray : Q → ℝ → T) (hrayc : Continuous fun p : Q × ℝ => ray p.1 p.2)
    (hgeod : ∀ q a b, 0 ≤ a → 0 ≤ b → dist (ray q a) (ray q b) = |a - b|)
    (hsurj : ∀ Y, ∃ q, ray q (dist o Y) = Y)
    (vert : Q → M) (hvc : Continuous vert)
    (hvert : ∀ q s, 0 ≤ s → N (ray q s) (vert q) = Real.exp (-s))
    (hdecay : ∀ q, ∃ B, 0 ≤ B ∧ ∀ H, (∃ C, ∀ s, 0 ≤ s → Real.exp s * N (ray q s) H ≤ C) →
      ∀ s, 0 ≤ s → N (ray q s) H ≤ B * Real.exp (-s) * N o H) :
    ∃ q B, 0 ≤ B ∧ ∀ t, 0 ≤ t → ∀ k : ℕ, N (σ^[k] (ray q t)) (vert q) ≤ B * Real.exp (-t) := by
  classical
  set x : ℕ → T := fun n => σ^[n] o with hx
  -- record times
  have hunb : ∀ R : ℝ, ∃ n, R < dist o (x n) := by
    intro R
    by_contra h
    push_neg at h
    apply horb
    refine (isBounded_closedBall (x := o) (r := R)).subset ?_
    rintro _ ⟨n, rfl⟩
    rw [mem_closedBall, dist_comm]
    exact h n
  set n : ℕ → ℕ := fun j : ℕ => Nat.find (hunb (j : ℝ)) with hn
  set R : ℕ → ℝ := fun j => dist o (x (n j)) with hR
  have hRj : ∀ j : ℕ, (j : ℝ) < R j := fun j => Nat.find_spec (hunb (j : ℝ))
  have hrec : ∀ j m, m ≤ n j → dist o (x m) ≤ R j := by
    intro j m hm
    rcases hm.lt_or_eq with hlt | rfl
    · have := Nat.find_min (hunb (j : ℝ)) hlt
      push_neg at this
      exact this.trans (hRj j).le
    · exact le_rfl
  have hR0 : ∀ j, 0 ≤ R j := fun j => dist_nonneg
  -- initial directions
  choose q hq using fun j => hsurj (x (n j))
  obtain ⟨q₀, φ, hφ, hqφ⟩ := CompactSpace.tendsto_subseq q
  obtain ⟨B, hB, hdec⟩ := hdecay q₀
  refine ⟨q₀, B, hB, fun t ht k => ?_⟩
  set δ := dist (σ o) o with hδ
  have hφtop : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hRtop : Tendsto (fun j => R (φ j)) atTop atTop := by
    refine tendsto_atTop_mono (fun j => (hRj (φ j)).le) ?_
    exact tendsto_natCast_atTop_atTop.comp hφtop
  -- eventually `n_{φ j} ≥ k`
  have hnk : ∀ᶠ j in atTop, k ≤ n (φ j) := by
    set Mk := ∑ m ∈ Finset.range k, dist o (x m) with hMk
    filter_upwards [hRtop.eventually_gt_atTop Mk] with j hj
    by_contra hlt
    push_neg at hlt
    have : R (φ j) ≤ Mk :=
      Finset.single_le_sum (f := fun m => dist o (x m)) (fun _ _ => dist_nonneg)
        (Finset.mem_range.2 hlt)
    linarith
  -- maximisers from `x_{n_j - k}` to `X_t`
  choose U hU1 hU2 using fun j =>
    hmax (x (n (φ j) - k)) (ray q₀ t) (Real.exp (-R (φ j))) (Real.exp_pos _)
  have hUo : ∀ j, U j ∈ {F | N o F ≤ 1} := by
    intro j
    show N o (U j) ≤ 1
    have h1 := hlip (x (n (φ j) - k)) o (U j)
    rw [hU1 j] at h1
    have h2 : dist (x (n (φ j) - k)) o ≤ R (φ j) := by
      rw [dist_comm]; exact hrec _ _ (Nat.sub_le _ _)
    calc N o (U j) ≤ Real.exp (dist (x (n (φ j) - k)) o) * Real.exp (-R (φ j)) := h1
      _ ≤ Real.exp (R (φ j)) * Real.exp (-R (φ j)) := by gcongr
      _ = 1 := by rw [← Real.exp_add]; simp
  obtain ⟨U₀, hU₀, ψ, hψ, hUψ⟩ := hcpt.tendsto_subseq hUo
  have hψtop : Tendsto ψ atTop atTop := hψ.tendsto_atTop
  have hqψ : Tendsto (fun j => q (φ (ψ j))) atTop (𝓝 q₀) := hqφ.comp hψtop
  have hRψ : Tendsto (fun j => R (φ (ψ j))) atTop atTop := hRtop.comp hψtop
  have hnkψ : ∀ᶠ j in atTop, k ≤ n (φ (ψ j)) := hψtop.eventually hnk
  -- `x_{n_j}` is `σ^k x_{n_j - k}`
  have hxk : ∀ j, k ≤ n (φ j) → x (n (φ j)) = σ^[k] (x (n (φ j) - k)) := by
    intro j hj
    simp only [hx]
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hj]
  have hxdist : ∀ j, k ≤ n (φ j) → dist (x (n (φ j))) (x (n (φ j) - k)) ≤ k * δ := by
    intro j hj
    rw [hxk j hj]
    simp only [hx]
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply]
    exact (dist_iterate_le hσ _ _ _).trans (dist_iterate_self_le hσ k o)
  have hray : ∀ j, ray (q j) (R j) = x (n j) := hq
  -- Claim A: `U₀` decays along the ray
  have hA : ∀ s, 0 ≤ s → N (ray q₀ s) U₀ ≤ Real.exp (k * δ - s) := by
    intro s hs
    have hlim : Tendsto (fun j => N (ray (q (φ (ψ j))) s) (U (ψ j))) atTop
        (𝓝 (N (ray q₀ s) U₀)) := by
      have h1 : Tendsto (fun j => ray (q (φ (ψ j))) s) atTop (𝓝 (ray q₀ s)) :=
        (hrayc.tendsto (q₀, s)).comp (hqψ.prodMk_nhds tendsto_const_nhds)
      exact (hN.tendsto (ray q₀ s, U₀)).comp (h1.prodMk_nhds hUψ)
    refine le_of_tendsto hlim ?_
    filter_upwards [hRψ.eventually_ge_atTop s, hnkψ] with j hjs hjk
    set i := φ (ψ j)
    have hd1 : dist (ray (q i) s) (x (n i)) = R i - s := by
      rw [← hray i, hgeod _ _ _ hs (hR0 i), abs_sub_comm, abs_of_nonneg (by linarith)]
    have hd2 : dist (x (n i - k)) (ray (q i) s) ≤ R i - s + k * δ := by
      rw [dist_comm]
      calc dist (ray (q i) s) (x (n i - k)) ≤ dist (ray (q i) s) (x (n i)) +
            dist (x (n i)) (x (n i - k)) := dist_triangle _ _ _
        _ ≤ R i - s + k * δ := by rw [hd1]; exact add_le_add le_rfl (hxdist (ψ j) hjk)
    have h3 := hlip (x (n i - k)) (ray (q i) s) (U (ψ j))
    rw [hU1 (ψ j)] at h3
    calc N (ray (q i) s) (U (ψ j)) ≤ Real.exp (dist (x (n i - k)) (ray (q i) s)) *
          Real.exp (-R i) := h3
      _ ≤ Real.exp (R i - s + k * δ) * Real.exp (-R i) := by gcongr
      _ = Real.exp (k * δ - s) := by rw [← Real.exp_add]; ring_nf
  -- hence the finite-dimensional decay applies to `U₀`
  have hU₀t : N (ray q₀ t) U₀ ≤ B * Real.exp (-t) := by
    have h := hdec U₀ ⟨Real.exp (k * δ), fun s hs => ?_⟩ t ht
    · calc N (ray q₀ t) U₀ ≤ B * Real.exp (-t) * N o U₀ := h
        _ ≤ B * Real.exp (-t) * 1 := by
          gcongr
          exact hU₀
        _ = B * Real.exp (-t) := mul_one _
    · calc Real.exp s * N (ray q₀ s) U₀ ≤ Real.exp s * Real.exp (k * δ - s) :=
            mul_le_mul_of_nonneg_left (hA s hs) (Real.exp_pos s).le
        _ = Real.exp (k * δ) := by rw [← Real.exp_add]; ring_nf
  -- Claim B and the limit
  have hB' : ∀ j, k ≤ n (φ j) →
      N (σ^[k] (ray q₀ t)) (vert (q (φ j))) ≤ N (ray q₀ t) (U j) := by
    intro j hj
    have h1 := hlip (x (n (φ j))) (σ^[k] (ray q₀ t)) (vert (q (φ j)))
    rw [← hray (φ j), hvert _ _ (hR0 _), hray (φ j)] at h1
    have h2 : dist (x (n (φ j))) (σ^[k] (ray q₀ t)) ≤ dist (x (n (φ j) - k)) (ray q₀ t) := by
      rw [hxk j hj]; exact dist_iterate_le hσ k _ _
    rw [hU2 j]
    calc N (σ^[k] (ray q₀ t)) (vert (q (φ j))) ≤
          Real.exp (dist (x (n (φ j))) (σ^[k] (ray q₀ t))) * Real.exp (-R (φ j)) := h1
      _ ≤ Real.exp (dist (x (n (φ j) - k)) (ray q₀ t)) * Real.exp (-R (φ j)) := by gcongr
      _ = Real.exp (-R (φ j)) * Real.exp (dist (x (n (φ j) - k)) (ray q₀ t)) := mul_comm _ _
  have hlimL : Tendsto (fun j => N (σ^[k] (ray q₀ t)) (vert (q (φ (ψ j))))) atTop
      (𝓝 (N (σ^[k] (ray q₀ t)) (vert q₀))) :=
    (hN.tendsto (σ^[k] (ray q₀ t), vert q₀)).comp
      (tendsto_const_nhds.prodMk_nhds ((hvc.tendsto q₀).comp hqψ))
  have hlimR : Tendsto (fun j => N (ray q₀ t) (U (ψ j))) atTop (𝓝 (N (ray q₀ t) U₀)) :=
    (hN.tendsto (ray q₀ t, U₀)).comp (tendsto_const_nhds.prodMk_nhds hUψ)
  have hle : N (σ^[k] (ray q₀ t)) (vert q₀) ≤ N (ray q₀ t) U₀ :=
    le_of_tendsto_of_tendsto hlimL hlimR (by
      filter_upwards [hnkψ] with j hj
      exact hB' (ψ j) hj)
  exact hle.trans hU₀t

end Thurston
