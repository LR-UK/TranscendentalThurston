module

public import Thurston.Topology.BandInjective

@[expose] public section

/-! # Lifting an embedded annulus to the disc cover (band route A, packaging)

Let `e` be continuous on the round annulus `r₁ < |z| < r₂` with values in `X ∖ A`, and let `Γc` be
a periodic lift of its core loop at radius `ρ`, `π(Γc s) = e(ρ e^{2πis})`, with deck element `G`
(`Γc(s+1) = G(Γc s)`).

* `eq_of_lift_line`: two continuous lifts `ℝ → 𝔻` of the same path that agree at `0` are equal.
* `exists_strip_lift`: on the strip `T = {log r₁ < Re w < log r₂}`, the map `w ↦ e(exp w)` has a
  continuous lift `E` through `π` with `E(log ρ + 2πis) = Γc s` and `E(w + 2πi) = G(E w)`.
-/

open Set Metric Complex Topology Filter

noncomputable section

namespace Thurston.MS.IsHoloDiscCover

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {A : Set X} {π : ℂ → X}

/-- **Uniqueness of lifts of paths from the line.** -/
theorem eq_of_lift_line (hπ : IsHoloDiscCover A π) {a b : ℝ → ℂ} (ha : Continuous a)
    (hb : Continuous b) (had : ∀ s, ‖a s‖ < 1) (hbd : ∀ s, ‖b s‖ < 1)
    (hab : ∀ s, π (a s) = π (b s)) (h0 : a 0 = b 0) : a = b := by
  have h := hπ.eqOn_of_lift (U := univ) isOpen_univ convex_univ
    (G₁ := fun z => a z.re) (G₂ := fun z => b z.re)
    (ha.comp continuous_re).continuousOn (hb.comp continuous_re).continuousOn
    (fun z _ => had _) (fun z _ => hbd _) (fun z _ => hab _) (mem_univ (0 : ℂ)) (by simpa using h0)
  funext s
  simpa using h (mem_univ (s : ℂ))

/-- The log-strip of an annulus. -/
def logStrip (r₁ r₂ : ℝ) : Set ℂ := {w | Real.log r₁ < w.re ∧ w.re < Real.log r₂}

theorem isOpen_logStrip (r₁ r₂ : ℝ) : IsOpen (logStrip r₁ r₂) :=
  (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)

theorem convex_logStrip (r₁ r₂ : ℝ) : Convex ℝ (logStrip r₁ r₂) :=
  (convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)

theorem exp_mem_annulus {r₁ r₂ : ℝ} (h0 : 0 < r₁) (h12 : r₁ < r₂) {w : ℂ}
    (hw : w ∈ logStrip r₁ r₂) : exp w ∈ LiZhongQC.annulus r₁ r₂ := by
  have hr₂ : 0 < r₂ := h0.trans h12
  constructor
  · rw [norm_exp, ← Real.exp_log h0]; exact Real.exp_lt_exp.2 hw.1
  · rw [norm_exp, ← Real.exp_log hr₂]; exact Real.exp_lt_exp.2 hw.2

/-- **Lift of an annulus to the disc cover, with its deck element.** -/
theorem exists_strip_lift (hπ : IsHoloDiscCover A π) {e : ℂ → X} {r₁ r₂ ρ : ℝ} (h0 : 0 < r₁)
    (h12 : r₁ < r₂) (hρ : r₁ < ρ ∧ ρ < r₂) (he : ContinuousOn e (LiZhongQC.annulus r₁ r₂))
    (heA : ∀ z ∈ LiZhongQC.annulus r₁ r₂, e z ∉ A) {Γc : C(ℝ, ball (0 : ℂ) 1)}
    (hΓc : ∀ s : ℝ, π (Γc s) = e (ρ * exp (2 * Real.pi * s * I))) {G : ℂ → ℂ}
    (hG : IsDiskAutPlus G) (hGπ : ∀ z : ℂ, ‖z‖ < 1 → π (G z) = π z)
    (hGΓ : ∀ s, (Γc (s + 1) : ℂ) = G (Γc s)) :
    ∃ E : ℂ → ℂ, ContinuousOn E (logStrip r₁ r₂) ∧
      (∀ w ∈ logStrip r₁ r₂, ‖E w‖ < 1 ∧ π (E w) = e (exp w)) ∧
      (∀ s : ℝ, E (Real.log ρ + 2 * Real.pi * s * I) = Γc s) ∧
      ∀ w ∈ logStrip r₁ r₂, E (w + 2 * Real.pi * I) = G (E w) := by
  have hρ0 : 0 < ρ := h0.trans hρ.1
  set T := logStrip r₁ r₂
  have hTo := isOpen_logStrip r₁ r₂
  have hTc := convex_logStrip r₁ r₂
  have hexpT : ∀ w ∈ T, exp w ∈ LiZhongQC.annulus r₁ r₂ := fun w hw => exp_mem_annulus h0 h12 hw
  have hfc : ContinuousOn (fun w => e (exp w)) T :=
    he.comp continuous_exp.continuousOn fun w hw => hexpT w hw
  have hline : ∀ s : ℝ, (Real.log ρ : ℂ) + 2 * Real.pi * s * I ∈ T := fun s => by
    show Real.log r₁ < _ ∧ _ < Real.log r₂
    simp only [add_re, ofReal_re, mul_re, I_re, I_im, mul_zero, mul_one, ofReal_im, zero_mul,
      sub_zero, re_ofNat, im_ofNat, mul_im, zero_add, add_zero]
    exact ⟨Real.log_lt_log h0 hρ.1, Real.log_lt_log hρ0 hρ.2⟩
  have hexpline : ∀ s : ℝ, exp ((Real.log ρ : ℂ) + 2 * Real.pi * s * I) =
      ρ * exp (2 * Real.pi * s * I) := fun s => by
    rw [exp_add, ← ofReal_exp, Real.exp_log hρ0]
  have hd : ∀ s, ‖(Γc s : ℂ)‖ < 1 := fun s => mem_ball_zero_iff.1 (Γc s).2
  obtain ⟨E, hEc, hE, hE0⟩ := hπ.exists_lift hTo hTc hfc (fun w hw => heA _ (hexpT w hw))
    (hline 0) (hd 0) (by rw [hΓc, hexpline]; try simp)
  -- `E` agrees with `Γc` along the core line
  have hlineE : ∀ s : ℝ, E (Real.log ρ + 2 * Real.pi * s * I) = Γc s := by
    have hcont : Continuous fun s : ℝ => E (Real.log ρ + 2 * Real.pi * s * I) :=
      hEc.comp_continuous (by fun_prop) hline
    have := eq_of_lift_line hπ hcont (continuous_subtype_val.comp Γc.continuous)
      (fun s => (hE _ (hline s)).1) hd
      (fun s => by rw [(hE _ (hline s)).2, hexpline]; exact (hΓc s).symm)
      (by simpa using hE0)
    exact congrFun this
  refine ⟨E, hEc, hE, hlineE, fun w hw => ?_⟩
  -- both sides lift `w ↦ e(exp w)` and agree on the core line
  have hT2 : ∀ w ∈ T, w + 2 * Real.pi * I ∈ T := fun w hw => by
    obtain ⟨h1, h2⟩ := hw
    have hre : (w + 2 * Real.pi * I).re = w.re := by simp
    show Real.log r₁ < _ ∧ _ < Real.log r₂
    rw [hre]; exact ⟨h1, h2⟩
  have hGc : ContinuousOn G (ball 0 1) := fun z hz =>
    (IsDiskAutPlus.continuousAt hG (mem_ball_zero_iff.1 hz).le).continuousWithinAt
  have heq := hπ.eqOn_of_lift hTo hTc (G₁ := fun w => E (w + 2 * Real.pi * I))
    (G₂ := fun w => G (E w))
    (hEc.comp (continuous_id.add continuous_const).continuousOn fun w hw => hT2 w hw)
    (hGc.comp hEc fun w hw => mem_ball_zero_iff.2 (hE w hw).1)
    (fun w hw => (hE _ (hT2 w hw)).1)
    (fun w hw => isDiskAutPlus_mapsTo_disk G hG _ (hE w hw).1)
    (fun w hw => by
      rw [(hE _ (hT2 w hw)).2, hGπ _ (hE w hw).1, (hE w hw).2, exp_add, exp_two_pi_mul_I, mul_one])
    (hline 0) (by
      have h1 := hlineE 1
      have h0' := hlineE 0
      simp only [ofReal_one, mul_one, ofReal_zero, mul_zero, zero_mul, add_zero] at h1 h0'
      simp only [ofReal_zero, mul_zero, zero_mul, add_zero]
      rw [h1, h0']
      have := hGΓ 0
      rwa [zero_add] at this)
  exact heq hw

end Thurston.MS.IsHoloDiscCover
