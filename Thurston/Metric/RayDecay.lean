module

public import Thurston.Metric.RayLemma
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-! # Uniform decay along a ray from intersection theory (`eq:ray-fd`)

Fix a path `X : ℝ → T` (a Teichmüller ray). A foliation `H` *decays* along it
(`DecaysAlong N X H`) if `sup_{s ≥ 0} e^s N_{X_s}(H) < ∞`.

**Inputs** (classical properties of measured foliations and intersection):
- `i ≥ 0` is symmetric;
- the intersection inequality `i(H, L) ≤ N_X(H) N_X(L)`;
- duality attainment `N_X(H) ≤ i(H, L)` for some `L` with `N_X(L) ≤ 1` (the horizontal foliation
  of the Hubbard–Masur differential);
- a zero foliation, scaling, and addition of foliations with zero intersection (additivity of
  intersection on compatible supports, FLP);
- finite-dimensionality of the span of decaying intersection functions.

**Theorem** (`exists_uniform_decay`). There is one `B` such that every decaying `H` satisfies
`N_{X_s}(H) ≤ B e^{-s} N_{X_0}(H)` for `s ≥ 0`.

**Proof**. On the finite-dimensional span, point evaluations span the dual.
Choose a finite subfamily of evaluations that separates vectors in the span.
A linear left inverse then writes each intersection function as a fixed linear
combination with those evaluations as coefficients.
- Every element of `V` decays uniformly in the dual sense (`|w(L)| ≤ B_w e^{-s} N_{X_s}(L)`).
- Duality at `X_s` and the intersection inequality at `X_0` finish the proof.

`exists_ray_bound_of_intersection` combines this with Drach's lemma (`exists_ray_bound`).
-/

open Set Filter Topology

namespace Thurston

section Decay

variable {T M : Type*} (N : T → M → ℝ) (i : M → M → ℝ)

/-- `H` decays along the path `X`: `sup_{s ≥ 0} e^s N_{X_s}(H) < ∞`. -/
def DecaysAlong (X : ℝ → T) (H : M) : Prop :=
  ∃ C, ∀ s, 0 ≤ s → Real.exp s * N (X s) H ≤ C

variable {N i}

theorem DecaysAlong.le (_hN0 : ∀ X F, 0 ≤ N X F) {X : ℝ → T} {H : M} (h : DecaysAlong N X H) :
    ∃ C, 0 ≤ C ∧ ∀ s, 0 ≤ s → N (X s) H ≤ C * Real.exp (-s) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨max C 0, le_max_right _ _, fun s hs => ?_⟩
  have h1 := hC s hs
  have h2 : N (X s) H = Real.exp (-s) * (Real.exp s * N (X s) H) := by
    rw [← mul_assoc, ← Real.exp_add]; simp
  rw [h2, mul_comm (max C 0)]
  exact mul_le_mul_of_nonneg_left (h1.trans (le_max_left _ _)) (Real.exp_pos _).le

/-- Decaying foliations have zero intersection. -/
theorem DecaysAlong.inter_eq_zero (hN0 : ∀ X F, 0 ≤ N X F) (hi0 : ∀ H L, 0 ≤ i H L)
    (hile : ∀ X H L, i H L ≤ N X H * N X L) {X : ℝ → T} {H H' : M}
    (h : DecaysAlong N X H) (h' : DecaysAlong N X H') : i H H' = 0 := by
  obtain ⟨C, hC0, hC⟩ := h.le hN0
  obtain ⟨C', hC'0, hC'⟩ := h'.le hN0
  refine le_antisymm ?_ (hi0 _ _)
  by_contra hpos
  push Not at hpos
  -- choose `s` with `C C' e^{-2s} < i(H, H')`
  have hev : Tendsto (fun s : ℝ => C * C' * Real.exp (-s) * Real.exp (-s)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => Real.exp (-s)) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero
    simpa using ((h1.const_mul (C * C')).mul h1)
  have hev' : ∀ᶠ s in atTop, C * C' * Real.exp (-s) * Real.exp (-s) < i H H' ∧ (0 : ℝ) ≤ s :=
    (hev.eventually (gt_mem_nhds hpos)).and (eventually_ge_atTop (0 : ℝ))
  obtain ⟨s, hs, hs0⟩ := hev'.exists
  have := hile (X s) H H'
  have hb : N (X s) H * N (X s) H' ≤ (C * Real.exp (-s)) * (C' * Real.exp (-s)) :=
    mul_le_mul (hC s hs0) (hC' s hs0) (hN0 _ _) (by positivity)
  nlinarith

/-- **Nonnegative combinations of decaying foliations exist.** -/
theorem exists_nonneg_combination (hN0 : ∀ X F, 0 ≤ N X F) (hi0 : ∀ H L, 0 ≤ i H L)
    (hsymm : ∀ H L, i H L = i L H) (hile : ∀ X H L, i H L ≤ N X H * N X L)
    (hzero : ∃ Z, ∀ L, i Z L = 0)
    (hscale : ∀ c : ℝ, 0 ≤ c → ∀ H, ∃ H', ∀ L, i H' L = c * i H L)
    (hadd : ∀ H H', i H H' = 0 → ∃ K, ∀ L, i K L = i H L + i H' L)
    {X : ℝ → T} {ι : Type*} [DecidableEq ι] (s : Finset ι) (H : ι → M) (a : ι → ℝ)
    (hH : ∀ k ∈ s, DecaysAlong N X (H k)) (ha : ∀ k ∈ s, 0 ≤ a k) :
    ∃ K, ∀ L, i K L = ∑ k ∈ s, a k * i (H k) L := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨Z, hZ⟩ := hzero
    exact ⟨Z, fun L => by simp [hZ]⟩
  | insert j s hj ih =>
    obtain ⟨K, hK⟩ := ih (fun k hk => hH k (Finset.mem_insert_of_mem hk))
      (fun k hk => ha k (Finset.mem_insert_of_mem hk))
    obtain ⟨Hj, hHj⟩ := hscale (a j) (ha j (Finset.mem_insert_self j s)) (H j)
    have hzero' : i K Hj = 0 := by
      rw [hsymm, hHj, hsymm (H j) K, hK]
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [DecaysAlong.inter_eq_zero hN0 hi0 hile (hH k (Finset.mem_insert_of_mem hk))
        (hH j (Finset.mem_insert_self j s))]
      ring
    obtain ⟨K', hK'⟩ := hadd K Hj hzero'
    refine ⟨K', fun L => ?_⟩
    rw [hK', hK, hHj, Finset.sum_insert hj]
    ring

/-- **Uniform decay along a ray** (`eq:ray-fd`). -/
theorem exists_uniform_decay (hN0 : ∀ X F, 0 ≤ N X F) (hi0 : ∀ H L, 0 ≤ i H L)
    (hile : ∀ X H L, i H L ≤ N X H * N X L)
    (hdual : ∀ X H, ∃ L, N X L ≤ 1 ∧ N X H ≤ i H L)
    (X : ℝ → T)
    (hfin : Module.Finite ℝ
      (Submodule.span ℝ (range fun H : {H // DecaysAlong N X H} => i H.1))) :
    ∃ B, 0 ≤ B ∧ ∀ H, DecaysAlong N X H → ∀ s, 0 ≤ s →
      N (X s) H ≤ B * Real.exp (-s) * N (X 0) H := by
  classical
  set Cset := {H : M // DecaysAlong N X H}
  set g : Cset → M → ℝ := fun H L => i H.1 L with hg
  set V : Submodule ℝ (M → ℝ) := Submodule.span ℝ (Set.range g) with hV
  let _ : Module.Finite ℝ V := hfin
  let ev (L : M) : Module.Dual ℝ V :=
    (LinearMap.proj (R := ℝ) (φ := fun _ : M => ℝ) L).comp V.subtype
  have hspan : Submodule.span ℝ (range ev) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro v hv
    by_contra! h
    apply hv
    apply Subtype.ext
    funext L
    exact h (ev L) (mem_range_self L)
  obtain ⟨J, Lt, -, hselected, hIndependent⟩ := exists_linearIndependent' ℝ ev
  let _ : Finite J := hIndependent.finite
  let _ : Fintype J := Fintype.ofFinite J
  set Φ : V →ₗ[ℝ] (J → ℝ) :=
    (LinearMap.pi fun d => LinearMap.proj (R := ℝ) (φ := fun _ : M => ℝ) (Lt d)).comp V.subtype
    with hΦ
  have hinj : LinearMap.ker Φ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro u hu
    have hker : (⊤ : Submodule ℝ (Module.Dual ℝ V)) ≤ LinearMap.ker (Module.Dual.eval ℝ V u) := by
      rw [← hspan, ← hselected]
      apply Submodule.span_le.2
      rintro _ ⟨d, rfl⟩
      exact congrFun hu d
    apply Subtype.ext
    funext L
    exact hker (Submodule.mem_top (x := ev L))
  obtain ⟨Ψ, hΨ⟩ := Φ.exists_leftInverse_of_injective hinj
  set w : J → M → ℝ := fun d => (Ψ (Pi.single d 1) : M → ℝ) with hw
  have hwV : ∀ d, w d ∈ V := fun d => (Ψ (Pi.single d 1)).2
  -- the expansion `i(H, ·) = Σ_d i(H, L_d) w_d`
  have hexp : ∀ H, DecaysAlong N X H → ∀ L, i H L = ∑ d, i H (Lt d) * w d L := by
    intro H hH L
    set u : V := ⟨g ⟨H, hH⟩, Submodule.subset_span ⟨⟨H, hH⟩, rfl⟩⟩ with hu
    have h1 : u = Ψ (Φ u) := by rw [← LinearMap.comp_apply, hΨ, LinearMap.id_apply]
    have h2 : Φ u = ∑ d, (Φ u d) • (Pi.single d 1 : J → ℝ) := by
      ext d'
      simp [Finset.sum_apply, Pi.single_apply]
    have e : u = ∑ d, (Φ u d) • Ψ (Pi.single d 1) := by
      conv_lhs => rw [h1, h2]
      rw [map_sum]
      simp only [map_smul]
    have h3 : (u : M → ℝ) = ∑ d, (Φ u d) • w d := by
      conv_lhs => rw [e]
      simp only [Submodule.coe_sum, Submodule.coe_smul, hw]
    have h4 := congrFun h3 L
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h4
    simpa [hu, hg, hΦ] using h4
  -- every element of `V` decays in the dual sense
  have hVb : ∀ v ∈ V, ∃ Bv, 0 ≤ Bv ∧ ∀ s, 0 ≤ s → ∀ L,
      |v L| ≤ Bv * Real.exp (-s) * N (X s) L := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨⟨H, hH⟩, rfl⟩ := hv
      obtain ⟨C, hC0, hC⟩ := hH.le hN0
      refine ⟨C, hC0, fun s hs L => ?_⟩
      simp only [hg]
      rw [abs_of_nonneg (hi0 _ _)]
      calc i H L ≤ N (X s) H * N (X s) L := hile _ _ _
        _ ≤ C * Real.exp (-s) * N (X s) L := mul_le_mul_of_nonneg_right (hC s hs) (hN0 _ _)
    | zero => exact ⟨0, le_rfl, fun s _ L => by simp⟩
    | add v v' _ _ h h' =>
      obtain ⟨B₁, hB₁, h₁⟩ := h
      obtain ⟨B₂, hB₂, h₂⟩ := h'
      refine ⟨B₁ + B₂, add_nonneg hB₁ hB₂, fun s hs L => ?_⟩
      simp only [Pi.add_apply]
      calc |v L + v' L| ≤ |v L| + |v' L| := abs_add_le _ _
        _ ≤ B₁ * Real.exp (-s) * N (X s) L + B₂ * Real.exp (-s) * N (X s) L :=
          add_le_add (h₁ s hs L) (h₂ s hs L)
        _ = (B₁ + B₂) * Real.exp (-s) * N (X s) L := by ring
    | smul a v _ h =>
      obtain ⟨B₁, hB₁, h₁⟩ := h
      refine ⟨|a| * B₁, mul_nonneg (abs_nonneg _) hB₁, fun s hs L => ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
      calc |a| * |v L| ≤ |a| * (B₁ * Real.exp (-s) * N (X s) L) :=
            mul_le_mul_of_nonneg_left (h₁ s hs L) (abs_nonneg _)
        _ = |a| * B₁ * Real.exp (-s) * N (X s) L := by ring
  choose Bw hBw0 hBw using fun d => hVb (w d) (hwV d)
  refine ⟨∑ d, N (X 0) (Lt d) * Bw d,
    Finset.sum_nonneg fun d _ => mul_nonneg (hN0 _ _) (hBw0 d), fun H hH s hs => ?_⟩
  obtain ⟨L, hL1, hL⟩ := hdual (X s) H
  calc N (X s) H ≤ i H L := hL
    _ = ∑ d, i H (Lt d) * w d L := hexp H hH L
    _ ≤ ∑ d, (N (X 0) H * N (X 0) (Lt d)) * (Bw d * Real.exp (-s) * 1) := by
      refine Finset.sum_le_sum fun d _ => ?_
      calc i H (Lt d) * w d L ≤ i H (Lt d) * |w d L| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (hi0 _ _)
        _ ≤ (N (X 0) H * N (X 0) (Lt d)) * (Bw d * Real.exp (-s) * 1) := by
          refine mul_le_mul (hile _ _ _) ?_ (abs_nonneg _) (mul_nonneg (hN0 _ _) (hN0 _ _))
          calc |w d L| ≤ Bw d * Real.exp (-s) * N (X s) L := hBw d s hs L
            _ ≤ Bw d * Real.exp (-s) * 1 :=
              mul_le_mul_of_nonneg_left hL1 (mul_nonneg (hBw0 d) (Real.exp_pos _).le)
    _ = (∑ d, N (X 0) (Lt d) * Bw d) * Real.exp (-s) * N (X 0) H := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => ?_
      ring

end Decay

/-- **Drach's ray lemma from intersection theory.** `exists_ray_bound` with `hdecay` supplied by
`exists_uniform_decay`. -/
theorem exists_ray_bound_of_intersection {T M Q : Type*} [MetricSpace T] [TopologicalSpace M]
    [FirstCountableTopology M] [TopologicalSpace Q] [CompactSpace Q] [FirstCountableTopology Q]
    (σ : T → T) (hσ : ∀ x y, dist (σ x) (σ y) ≤ dist x y) (o : T)
    (horb : ¬ Bornology.IsBounded (range fun n => σ^[n] o))
    (N : T → M → ℝ) (hN : Continuous fun p : T × M => N p.1 p.2) (hN0 : ∀ X F, 0 ≤ N X F)
    (hlip : ∀ X Y F, N Y F ≤ Real.exp (dist X Y) * N X F)
    (hmax : ∀ X Y (c : ℝ), 0 < c → ∃ U, N X U = c ∧ N Y U = c * Real.exp (dist X Y))
    (hcpt : IsCompact {F | N o F ≤ 1})
    (ray : Q → ℝ → T) (hrayc : Continuous fun p : Q × ℝ => ray p.1 p.2)
    (hgeod : ∀ q a b, 0 ≤ a → 0 ≤ b → dist (ray q a) (ray q b) = |a - b|)
    (hray0 : ∀ q, ray q 0 = o) (hsurj : ∀ Y, ∃ q, ray q (dist o Y) = Y)
    (vert : Q → M) (hvc : Continuous vert)
    (hvert : ∀ q s, 0 ≤ s → N (ray q s) (vert q) = Real.exp (-s))
    (i : M → M → ℝ) (hi0 : ∀ H L, 0 ≤ i H L)
    (hile : ∀ X H L, i H L ≤ N X H * N X L) (hdual : ∀ X H, ∃ L, N X L ≤ 1 ∧ N X H ≤ i H L)
    (hfin : ∀ q, Module.Finite ℝ
      (Submodule.span ℝ (range fun H : {H // DecaysAlong N (ray q) H} => i H.1))) :
    ∃ q B, 0 ≤ B ∧ ∀ t, 0 ≤ t → ∀ k : ℕ, N (σ^[k] (ray q t)) (vert q) ≤ B * Real.exp (-t) := by
  refine exists_ray_bound σ hσ o horb N hN hlip hmax hcpt ray hrayc hgeod hsurj vert hvc hvert
    fun q => ?_
  obtain ⟨B, hB, h⟩ := exists_uniform_decay hN0 hi0 hile hdual (ray q) (hfin q)
  refine ⟨B, hB, fun H hH s hs => ?_⟩
  have := h H hH s hs
  rwa [hray0] at this

end Thurston
