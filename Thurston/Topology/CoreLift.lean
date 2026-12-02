module

public import Thurston.Topology.JordanWinding
public import Thurston.Topology.SameDeck
public import Thurston.Topology.AnnularProjection
public import Mathlib.Analysis.Complex.CoveringMap

@[expose] public section

/-! # Jordan loops in the round annular cover project into the class (band route A, M1)

Let `G` be a dilation deck element (`N ∘ G = kN`, `ℓ = |log k|`) with a periodic lift `Γγ` of `γ`.
Let `c` be an injective loop in the round annulus `dilAnnulus ℓ` with `0` in the filled hull of its
image.

* `exists_log_lift`: a loop in `ℂ ∖ {0}` has a continuous logarithm along the line, which gains
  `2πim` per period.
* `log_winding_ne_zero`: `m ≠ 0` when `0` lies in the filled hull of the image.
* `annProj_loop_homotopic`: the projection `annProj ∘ c` is freely homotopic to `γ` or to its
  reverse. The log lift gives a lift to `ℍ` whose deck element is the dilation by `k^{±1}`
  (`winding_eq_one_or_neg_one`), and `homotopic_of_same_deck` applies.
-/

open Set Metric Complex Topology Filter TauCeti

noncomputable section

namespace Thurston

/-- **Continuous logarithm of a loop along the line.** -/
theorem exists_log_lift (c : C(Circle, ℂ)) (hc0 : ∀ θ, c θ ≠ 0) :
    ∃ L : ℝ → ℂ, Continuous L ∧ (∀ s : ℝ, c (Circle.exp (2 * Real.pi * s)) = exp (L s)) ∧
      ∃ m : ℤ, ∀ s, L (s + 1) = L s + 2 * Real.pi * I * m := by
  have cov := Complex.isCoveringMap_exp
  let f : C(ℝ, {z : ℂ // z ≠ 0}) :=
    ⟨fun s => ⟨c (Circle.exp (2 * Real.pi * s)), hc0 _⟩, by fun_prop⟩
  obtain ⟨F, ⟨-, hF⟩, -⟩ := cov.existsUnique_continuousMap_lifts f 0
    (log (c (Circle.exp (2 * Real.pi * 0)))) (Subtype.ext (exp_log (hc0 _)))
  have hFe : ∀ s, exp (F s) = c (Circle.exp (2 * Real.pi * s)) := fun s =>
    congrArg Subtype.val (congrFun hF s)
  refine ⟨F, F.continuous, fun s => (hFe s).symm, ?_⟩
  have hshift : ∀ s, exp (F s) = exp (F (s + 1)) := fun s => by
    rw [hFe, hFe, mul_add, mul_one, Circle.exp_add_two_pi]
  obtain ⟨m, hm⟩ := exists_int_forall_eq_add_of_exp_eq F.continuous
    (F.continuous.comp (continuous_id.add continuous_const)) hshift
  refine ⟨m, fun s => ?_⟩
  have h1 : F (s + 1) = F s + ↑m * (2 * ↑Real.pi * I) := hm s
  rw [h1]; ring

/-- **A loop around `0` has nonzero winding.** -/
theorem log_winding_ne_zero (c : C(Circle, ℂ)) (hc : Function.Injective c) {L : ℝ → ℂ}
    (hL : Continuous L) (hcL : ∀ s : ℝ, c (Circle.exp (2 * Real.pi * s)) = exp (L s)) {m : ℤ}
    (hper : ∀ s, L (s + 1) = L s + 2 * Real.pi * I * m)
    (h0 : (0 : ℂ) ∈ filledHull (range c)) : m ≠ 0 := by
  rintro rfl
  -- `L` is periodic and descends to a logarithm on the circle
  have hP : Function.Periodic L 1 := fun s => by simpa using hper s
  have hq : Topology.IsQuotientMap Circle.exp :=
    Circle.isCoveringMap_exp.isQuotientMap (fun c => ⟨_, Circle.exp_arg c⟩)
  let g₀ : C(ℝ, ℂ) := ⟨fun θ => L (θ / (2 * Real.pi)), by fun_prop⟩
  have hfac : Function.FactorsThrough g₀ Circle.exp := fun a b hab => by
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 hab
    show L (a / (2 * Real.pi)) = L (b / (2 * Real.pi))
    have : a / (2 * Real.pi) = b / (2 * Real.pi) + n := by rw [hn]; field_simp
    rw [this]; simpa using hP.int_mul n (b / (2 * Real.pi))
  let g := hq.lift g₀ hfac
  have hg : ∀ s : ℝ, g (Circle.exp (2 * Real.pi * s)) = L s := fun s => by
    have := DFunLike.congr_fun (hq.lift_comp g₀ hfac) (2 * Real.pi * s)
    rw [ContinuousMap.comp_apply] at this
    rw [this]
    show L (2 * Real.pi * s / (2 * Real.pi)) = _
    rw [mul_div_cancel_left₀ _ (by positivity)]
  have hcover : ∀ θ : Circle, ∃ s : ℝ, Circle.exp (2 * Real.pi * s) = θ := fun θ =>
    ⟨Complex.arg θ / (2 * Real.pi), by
      rw [mul_div_cancel₀ _ (by positivity)]; exact Circle.exp_arg θ⟩
  have hge : ∀ θ, exp (g θ) = c θ := fun θ => by
    obtain ⟨s, rfl⟩ := hcover θ
    rw [hg, hcL]
  -- a continuous logarithm on the image
  have hemb : IsEmbedding c := (c.continuous.isClosedEmbedding hc).isEmbedding
  set e := hemb.toHomeomorph
  classical
  let Lc : ℂ → ℂ := fun z => if h : z ∈ range c then g (e.symm ⟨z, h⟩) else 0
  have hLc : ContinuousOn Lc (range c) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : (range c).domRestrict Lc = fun z => g (e.symm z) := by
      funext z
      show (if h : (z : ℂ) ∈ range c then g (e.symm ⟨z, h⟩) else 0) = g (e.symm z)
      rw [dif_pos z.2]
    rw [this]; exact g.continuous.comp e.symm.continuous
  have hLce : ∀ z ∈ range c, exp (Lc z) = z - 0 := fun z hz => by
    simp only [Lc, hz, dite_true, sub_zero, hge]
    have := congrArg Subtype.val (e.apply_symm_apply ⟨z, hz⟩)
    exact this
  have hlog : HasContinuousLogOn (fun z => z - 0) (range c) :=
    hasContinuousLogOn_iff.2 ⟨Lc, hLc, hLce⟩
  have hK : IsCompact (range c) := isCompact_range c.continuous
  exact ((hasContinuousLogOn_sub_iff_notMem_filledHull hK.isClosed hK.isBounded).1 hlog) h0

namespace MS.IsHoloDiscCover

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {A : Set X} {π : ℂ → X}

/-- **Jordan loops around the hole of the annular cover project into the class.** -/
theorem annProj_loop_homotopic (hπ : IsHoloDiscCover A π) {G : ℂ → ℂ}
    (hGd : ∀ z : ℂ, ‖z‖ < 1 → ‖G z‖ < 1) (hGπ : ∀ z : ℂ, ‖z‖ < 1 → π (G z) = π z)
    {ζ : ℂ} {x k : ℝ} (hζ : ‖ζ‖ = 1) (hk : 0 < k) (hk1 : k ≠ 1)
    (hkM : ∀ z : ℂ, ‖z‖ < 1 → cayleyAt ζ (G z) - x = k * (cayleyAt ζ z - x))
    (γ : C(Circle, (Aᶜ : Set X))) {Γγ : C(ℝ, ball (0 : ℂ) 1)}
    (hΓγ : ∀ s, π (Γγ s) = γ (Circle.exp (2 * Real.pi * s)))
    (hGΓγ : ∀ s, (Γγ (s + 1) : ℂ) = G (Γγ s))
    (c : C(Circle, ℂ)) (hc : Function.Injective c) (hcA : ∀ θ, c θ ∈ dilAnnulus |Real.log k|)
    (h0 : (0 : ℂ) ∈ filledHull (range c)) (δ : C(Circle, (Aᶜ : Set X)))
    (hδ : ∀ θ, (δ θ : X) = annProj π ζ x |Real.log k| (c θ)) :
    δ.Homotopic γ ∨ δ.Homotopic (reverseLoop γ) := by
  set ℓ := |Real.log k| with hℓdef
  have hℓ : 0 < ℓ := abs_pos.2 (Real.log_ne_zero_of_pos_of_ne_one hk hk1)
  have hc0 : ∀ θ, c θ ≠ 0 := fun θ h => by
    have := (hcA θ).1; rw [h, norm_zero] at this; linarith [Real.exp_pos (-(2 * Real.pi ^ 2 / ℓ))]
  obtain ⟨L, hLc, hcL, m, hper⟩ := exists_log_lift c hc0
  have hm0 := log_winding_ne_zero c hc hLc hcL hper h0
  have hm1 := winding_eq_one_or_neg_one c hc hLc hcL hper hm0
  -- the lift to `ℍ`
  set u : ℝ → ℂ := fun s => (ℓ : ℂ) * L s / (2 * Real.pi * I) with hu
  have hpiI : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have huim : ∀ s, (u s).im = -(ℓ * (L s).re / (2 * Real.pi)) := fun s => by
    have e : u s = -(I * (((ℓ / (2 * Real.pi) : ℝ) : ℂ) * L s)) := by
      have hπ0 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp only [hu]; rw [div_eq_iff hpiI]; push_cast; field_simp; ring_nf; rw [I_sq]; ring
    rw [e, neg_im, mul_im, I_re, I_im, zero_mul, one_mul, zero_add, re_ofReal_mul]
    ring
  have hLre : ∀ s, (L s).re = Real.log ‖c (Circle.exp (2 * Real.pi * s))‖ := fun s => by
    rw [hcL, norm_exp, Real.log_exp]
  have huim_mem : ∀ s, 0 < (u s).im ∧ (u s).im < Real.pi := fun s => by
    have hmem := hcA (Circle.exp (2 * Real.pi * s))
    have hn0 : 0 < ‖c (Circle.exp (2 * Real.pi * s))‖ := norm_pos_iff.2 (hc0 _)
    have hl1 : Real.log ‖c (Circle.exp (2 * Real.pi * s))‖ < 0 := Real.log_neg hn0 hmem.2
    have hl2 : -(2 * Real.pi ^ 2 / ℓ) < Real.log ‖c (Circle.exp (2 * Real.pi * s))‖ := by
      rw [Real.lt_log_iff_exp_lt hn0]; exact hmem.1
    rw [huim, hLre]
    have hp := Real.pi_pos
    constructor
    · have : ℓ * Real.log ‖c (Circle.exp (2 * Real.pi * s))‖ < 0 := mul_neg_of_pos_of_neg hℓ hl1
      have := div_neg_of_neg_of_pos this (by positivity : (0 : ℝ) < 2 * Real.pi)
      linarith
    · rw [neg_lt, lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]
      have h3 : ℓ * (-(2 * Real.pi ^ 2 / ℓ)) < ℓ * Real.log ‖c (Circle.exp (2 * Real.pi * s))‖ :=
        mul_lt_mul_of_pos_left hl2 hℓ
      have e : ℓ * (-(2 * Real.pi ^ 2 / ℓ)) = -Real.pi * (2 * Real.pi) := by field_simp; try ring
      linarith
  set v : ℝ → ℂ := fun s => exp (u s) with hv
  have hvim : ∀ s, 0 < (v s).im := fun s => by
    simp only [hv, exp_im]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (huim_mem s).1 (huim_mem s).2)
  have hvq : ∀ s, hqMap ℓ (v s) = c (Circle.exp (2 * Real.pi * s)) := fun s => by
    have hlog : log (v s) = u s :=
      log_exp (by linarith [(huim_mem s).1, Real.pi_pos]) (huim_mem s).2.le
    have hℓ0 : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ.ne'
    rw [hqMap, hlog, hcL]
    have hπ0 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    congr 1; simp only [hu]; field_simp
  have hvc : Continuous v := by
    simp only [hv, hu]; exact ((continuous_const.mul hLc).div_const _).cexp
  have hvs : ∀ s, v (s + 1) = exp (ℓ * m) * v s := fun s => by
    simp only [hv, hu, hper, ← exp_add]
    congr 1; field_simp; ring
  -- the periodic lift in the disc
  have hΓd : ∀ s, ‖cayleyInv ζ x (v s)‖ < 1 := fun s => norm_cayleyInv_lt hζ (hvim s)
  let Γc : C(ℝ, ball (0 : ℂ) 1) :=
    ⟨fun s => ⟨cayleyInv ζ x (v s), mem_ball_zero_iff.2 (hΓd s)⟩,
      (continuousOn_cayleyInv.comp_continuous hvc hvim).subtype_mk _⟩
  have hΓc : ∀ s, π (Γc s) = δ (Circle.exp (2 * Real.pi * s)) := fun s => by
    show π (cayleyInv ζ x (v s)) = _
    rw [hδ, ← hvq, annProj_hqMap hGd hGπ hζ hk hk1 hkM (hvim s)]
  have hG_eq : ∀ z : ℂ, ‖z‖ < 1 → G z = cayleyInv ζ x (k * (cayleyAt ζ z - x)) := fun z hz => by
    rw [← hkM z hz, cayleyInv_cayleyAt hζ (hGd z hz)]
  obtain ⟨σ, hσ, hkσ⟩ := exists_sign_exp hk hk1
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  -- the dilation factor is `k` or `k⁻¹`
  have hfac : exp (ℓ * m) = k ∨ exp (ℓ * m) = (k : ℂ)⁻¹ := by
    rcases hm1 with rfl | rfl <;> rcases hσ with rfl | rfl
    · left; rw [hkσ]; push_cast; ring_nf; try rfl
    · right; rw [hkσ, ← exp_neg]; push_cast; ring_nf; try rfl
    · right; rw [hkσ, ← exp_neg]; push_cast; ring_nf; try rfl
    · left; rw [hkσ]; push_cast; ring_nf; try rfl
  rcases hfac with hf | hf
  · -- deck element `G`
    left
    have hGΓc : ∀ s, (Γc (s + 1) : ℂ) = G (Γc s) := fun s => by
      show cayleyInv ζ x (v (s + 1)) = G (cayleyInv ζ x (v s))
      rw [hG_eq _ (hΓd s), cayleyAt_cayleyInv hζ (hvim s), hvs, hf]
    exact homotopic_of_same_deck hπ δ γ hΓc hΓγ hGd hGπ hGΓc hGΓγ hζ hk hkM
  · -- deck element `G⁻¹`: reverse
    right
    let Γr : C(ℝ, ball (0 : ℂ) 1) := Γc.comp ⟨fun s => -s, continuous_neg⟩
    have hΓr : ∀ s, π (Γr s) = reverseLoop δ (Circle.exp (2 * Real.pi * s)) := fun s => by
      show π (Γc (-s)) = δ ((Circle.exp (2 * Real.pi * s))⁻¹)
      rw [hΓc, ← Circle.exp_neg, mul_neg]
    have hGΓr : ∀ s, (Γr (s + 1) : ℂ) = G (Γr s) := fun s => by
      show cayleyInv ζ x (v (-(s + 1))) = G (cayleyInv ζ x (v (-s)))
      rw [hG_eq _ (hΓd _), cayleyAt_cayleyInv hζ (hvim _)]
      have h := hvs (-(s + 1))
      rw [show -(s + 1) + 1 = -s by ring, hf] at h
      rw [h, ← mul_assoc, mul_inv_cancel₀ hk0, one_mul]
    have := homotopic_of_same_deck hπ (reverseLoop δ) γ hΓr hΓγ hGd hGπ hGΓr hGΓγ hζ hk hkM
    have := homotopic_reverseLoop this
    rwa [reverseLoop_reverseLoop] at this

end MS.IsHoloDiscCover

end Thurston
