module

public import Thurston.Levy.SqrtCoordinate
public import Thurston.Modulus.HalfPlaneQuotient
public import LiZhongQC.Lemmas.Conformal

@[expose] public section

/-! # A long flat cylinder in a collar (`thm:levy`, case `δ > 0`; Option 3, Stage 7.3)

Manuscript: "The quotient of this smaller straight strip is a flat cylinder of modulus tending to
infinity. In its coordinate the flat metric is a constant multiple of the Euclidean metric."

**Theorem** (`exists_long_cylinder`). Let `F` be holomorphic and injective on the strip
`S = {A < Re w < B}`, with `F(w + 2πi) = F(w) + 2πi`, and suppose `F(S)` contains the straight
strip `T = {A' < Re ℓ < B'}`. Then `E(ξ) = exp(F⁻¹(log ξ))` is a well-defined, holomorphic,
injective map of the round annulus `{e^{A'} < |ξ| < e^{B'}}` into the collar annulus
`{e^A < |ζ| < e^B}`. It is an embedded annulus of modulus `(B' - A')/(2π)`.

With `exists_flat_coordinate` and `mem_image_of_trimmed`, one can take
`A' = A + 1 + Re c` and `B' = B - 1 + Re c`. The modulus is then `(B - A - 2)/(2π)`, which tends to
infinity with the collar length.

**Proof.** Let `F⁻¹` be the holomorphic inverse on `F(S)` (Li–Zhong `IsConformalOnto.symm`).
Periodicity gives `F⁻¹(ℓ + 2πik) = F⁻¹(ℓ) + 2πik` on `T`, so `exp ∘ F⁻¹` is independent of the
choice of logarithm. Holomorphy follows from local branches of `log`, and injectivity by applying
`F`.
-/

open Set Complex Filter Topology
open scoped Real Manifold

noncomputable section

namespace Thurston

variable {A B A' B' : ℝ} {F : ℂ → ℂ}

/-- A local logarithm: `logAt θ ξ = log(ξ e^{-iθ}) + iθ`. -/
def logAt (θ : ℝ) (ξ : ℂ) : ℂ := log (ξ * exp (-(θ * I))) + θ * I

theorem exp_logAt {θ : ℝ} {ξ : ℂ} (hξ : ξ ≠ 0) : exp (logAt θ ξ) = ξ := by
  rw [logAt, exp_add, exp_log (mul_ne_zero hξ (exp_ne_zero _)), mul_assoc, ← exp_add,
    neg_add_cancel, exp_zero, mul_one]

theorem logAt_re (θ : ℝ) (ξ : ℂ) : (logAt θ ξ).re = Real.log ‖ξ‖ := by
  simp [logAt, log_re, norm_mul, norm_exp]

theorem mem_strip_logAt {θ : ℝ} {ξ : ℂ} (h1 : Real.exp A' < ‖ξ‖) (h2 : ‖ξ‖ < Real.exp B') :
    logAt θ ξ ∈ strip A' B' := by
  have hpos : 0 < ‖ξ‖ := (Real.exp_pos _).trans h1
  refine ⟨?_, ?_⟩ <;> rw [logAt_re]
  · rw [Real.lt_log_iff_exp_lt hpos]; exact h1
  · rw [Real.log_lt_iff_lt_exp hpos]; exact h2

/-- A periodic flat coordinate gives an embedded annulus carrying the
constant logarithmic quadratic coefficient and containing its deep strip. -/
theorem exists_long_cylinder_of_periodic_flat_coordinate (hd : DifferentiableOn ℂ F (strip A B)) (hinj : InjOn F (strip A B))
    (hper : ∀ w ∈ strip A B, F (w + 2 * π * I) = F w + 2 * π * I)
    (hAB' : A' < B') (hT : strip A' B' ⊆ F '' strip A B)
    (Φ : ℂ → ℂ) (c : ℂ) (hΦ : ∀ w ∈ strip A B, Φ (exp w) = c * deriv F w ^ 2) :
    ∃ E : ConfAnnulus ℂ, E.r₁ = Real.exp A' ∧ E.r₂ = Real.exp B' ∧
      E.mod = ENNReal.ofReal ((B' - A') / (2 * π)) ∧
      E.e '' E.dom ⊆ LiZhongQC.annulus (Real.exp A) (Real.exp B) ∧
      (∀ ξ ∈ E.dom, Φ (E.e ξ) / E.e ξ ^ 2 * deriv E.e ξ ^ 2 = c / ξ ^ 2) ∧
      ∀ w ∈ strip A B, F w ∈ strip A' B' → exp w ∈ E.e '' E.dom := by
  set S := strip A B
  have hSo : IsOpen S := isOpen_strip A B
  have hconf : LiZhongQC.IsConformalOnto F S (F '' S) := ⟨hd, hinj, rfl⟩
  set G := Function.invFunOn F S with hG
  have hGconf := hconf.symm hSo
  have hGS : ∀ ℓ ∈ F '' S, G ℓ ∈ S := fun ℓ hℓ => by
    rw [← hGconf.2.2]; exact mem_image_of_mem G hℓ
  have hFG : ∀ ℓ ∈ F '' S, F (G ℓ) = ℓ := fun ℓ hℓ => Function.invFunOn_eq hℓ
  have hGF : ∀ w ∈ S, G (F w) = w := fun w hw => hinj.leftInvOn_invFunOn hw
  -- periodicity of the inverse
  have hGper : ∀ ℓ ∈ F '' S, ∀ k : ℤ, G (ℓ + k * (2 * π * I)) = G ℓ + k * (2 * π * I) := by
    rintro _ ⟨w, hw, rfl⟩ k
    rw [← periodic_int hper k w hw, hGF _ (add_int_mul_mem_strip hw k), hGF w hw]
  -- the open strip `T`
  have hTo : IsOpen (strip A' B') := isOpen_strip A' B'
  have hGd : ∀ ℓ ∈ strip A' B', DifferentiableAt ℂ G ℓ := fun ℓ hℓ =>
    (hGconf.1.mono hT).differentiableAt (hTo.mem_nhds hℓ)
  set R := LiZhongQC.annulus (Real.exp A') (Real.exp B')
  have hR0 : ∀ ξ ∈ R, ξ ≠ 0 := fun ξ hξ h => by
    have := hξ.1; rw [h, norm_zero] at this; linarith [Real.exp_pos A']
  have hlogT : ∀ θ : ℝ, ∀ ξ ∈ R, logAt θ ξ ∈ strip A' B' := fun θ ξ hξ =>
    mem_strip_logAt hξ.1 hξ.2
  -- independence of the branch
  have hindep : ∀ θ θ' : ℝ, ∀ ξ ∈ R, exp (G (logAt θ ξ)) = exp (G (logAt θ' ξ)) := by
    intro θ θ' ξ hξ
    have he : exp (logAt θ ξ) = exp (logAt θ' ξ) := by
      rw [exp_logAt (hR0 ξ hξ), exp_logAt (hR0 ξ hξ)]
    obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 he
    rw [hk, hGper _ (hT (hlogT θ' ξ hξ)) k, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  have hinjE : InjOn (fun ξ => exp (G (logAt 0 ξ))) R := by
    intro ξ₁ h₁ ξ₂ h₂ h
    obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 h
    have hF := congrArg F hk
    rw [hFG _ (hT (hlogT 0 ξ₁ h₁)), ← hGper _ (hT (hlogT 0 ξ₂ h₂)) k,
      hFG _ (by
        obtain ⟨w, hw, hwe⟩ := hT (hlogT 0 ξ₂ h₂)
        exact ⟨w + k * (2 * π * I), add_int_mul_mem_strip hw k,
          by rw [periodic_int hper k w hw, hwe]⟩)] at hF
    rw [← exp_logAt (θ := 0) (hR0 ξ₁ h₁), ← exp_logAt (θ := 0) (hR0 ξ₂ h₂), hF, exp_add,
      exp_int_mul_two_pi_mul_I, mul_one]
  let e (ξ : ℂ) := exp (G (logAt 0 ξ))
  have hlocal (ξ₀ : ℂ) (hξ₀ : ξ₀ ∈ R) :
      ∃ θ : ℝ, DifferentiableAt ℂ (logAt θ) ξ₀ ∧
        e =ᶠ[𝓝 ξ₀] fun ξ => exp (G (logAt θ ξ)) := by
    set θ := arg ξ₀
    have hslit : ξ₀ * exp (-(θ * I)) ∈ slitPlane := by
      have : ξ₀ * exp (-(θ * I)) = (‖ξ₀‖ : ℂ) := by
        conv_lhs => rw [← norm_mul_exp_arg_mul_I ξ₀]
        rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
      rw [this, ofReal_mem_slitPlane]; exact norm_pos_iff.2 (hR0 ξ₀ hξ₀)
    refine ⟨θ, ((differentiableAt_id.mul_const _).clog hslit).add_const _, ?_⟩
    filter_upwards [(LiZhongQC.isOpen_annulus _ _).mem_nhds hξ₀] with ξ hξ
    exact hindep 0 θ ξ hξ
  have hholo : ∀ ξ₀ ∈ R, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e ξ₀ := by
    intro ξ₀ hξ₀
    obtain ⟨θ, hlogd, he⟩ := hlocal ξ₀ hξ₀
    have hd' : DifferentiableAt ℂ (fun ξ => exp (G (logAt θ ξ))) ξ₀ :=
      ((hGd _ (hlogT θ ξ₀ hξ₀)).comp ξ₀ hlogd).cexp
    exact mdifferentiableAt_iff_differentiableAt.2 (hd'.congr_of_eventuallyEq he)
  refine ⟨{ r₁ := Real.exp A'
            r₂ := Real.exp B'
            pos := Real.exp_pos _
            lt := Real.exp_lt_exp.2 hAB'
            e := e
            inj := hinjE
            holo := hholo }, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · rw [ConfAnnulus.mod_eq]
    congr 1
    show Real.log (Real.exp B' / Real.exp A') / (2 * π) = (B' - A') / (2 * π)
    rw [← Real.exp_sub, Real.log_exp]
  · rintro _ ⟨ξ, hξ, rfl⟩
    have hw := hGS _ (hT (hlogT 0 ξ hξ))
    show Real.exp A < ‖exp _‖ ∧ ‖exp _‖ < Real.exp B
    rw [norm_exp]
    exact ⟨Real.exp_lt_exp.2 hw.1, Real.exp_lt_exp.2 hw.2⟩

  · intro ξ hξ
    obtain ⟨θ, hlogd, he⟩ := hlocal ξ hξ
    let ℓ := logAt θ ξ
    let w := G ℓ
    have hℓ := hlogT θ ξ hξ
    have hw := hGS ℓ (hT hℓ)
    have hFd := hd.differentiableAt (hSo.mem_nhds hw)
    have hGd' := hGd ℓ hℓ
    have hFGid : F ∘ G =ᶠ[𝓝 ℓ] id := by
      filter_upwards [hTo.mem_nhds hℓ] with z hz
      exact hFG z (hT hz)
    have h₁ : deriv F w * deriv G ℓ = 1 := by
      rw [← deriv_comp ℓ hFd hGd', hFGid.deriv_eq, deriv_id]
    have hExpId : exp ∘ logAt θ =ᶠ[𝓝 ξ] id := by
      filter_upwards [(LiZhongQC.isOpen_annulus _ _).mem_nhds hξ] with z hz
      exact exp_logAt (hR0 z hz)
    have h₂ : ξ * deriv (logAt θ) ξ = 1 := by
      have hder := deriv_comp ξ (hasDerivAt_exp ℓ).differentiableAt hlogd
      rwa [hExpId.deriv_eq, deriv_id, Complex.deriv_exp, exp_logAt (hR0 ξ hξ), eq_comm] at hder
    have hex : e ξ = exp w := he.eq_of_nhds
    have hder : deriv e ξ = exp w * (deriv G ℓ * deriv (logAt θ) ξ) := by
      rw [he.deriv_eq]
      change deriv (exp ∘ (G ∘ logAt θ)) ξ = _
      rw [deriv_comp ξ (hasDerivAt_exp w).differentiableAt (hGd'.comp ξ hlogd),
        Complex.deriv_exp, deriv_comp ξ hGd' hlogd] <;> rfl
    have hprod : deriv e ξ * deriv F w * ξ = e ξ := by
      rw [hder, hex]
      calc exp w * (deriv G ℓ * deriv (logAt θ) ξ) * deriv F w * ξ =
          exp w * ((deriv F w * deriv G ℓ) * (ξ * deriv (logAt θ) ξ)) := by ring
        _ = exp w := by rw [h₁, h₂, one_mul, mul_one]
    have he₀ : e ξ ≠ 0 := hex ▸ exp_ne_zero w
    change Φ (e ξ) / e ξ ^ 2 * deriv e ξ ^ 2 = c / ξ ^ 2
    rw [show Φ (e ξ) = c * deriv F w ^ 2 from hex.symm ▸ hΦ w hw]
    field_simp [he₀, hR0 ξ hξ]
    have hpow := congrArg (fun z : ℂ => z ^ 2) hprod
    linear_combination c * hpow
  · intro w hw hFw
    have hξ : exp (F w) ∈ R := by
      exact ⟨by simpa only [norm_exp] using Real.exp_lt_exp.2 hFw.1,
        by simpa only [norm_exp] using Real.exp_lt_exp.2 hFw.2⟩
    refine ⟨exp (F w), hξ, ?_⟩
    change exp (G (logAt 0 (exp (F w)))) = exp w
    obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 (exp_logAt (exp_ne_zero (F w)))
    rw [hk, hGper _ ⟨w, hw, rfl⟩ k, hGF w hw, exp_add, exp_int_mul_two_pi_mul_I, mul_one]

/-- A periodic injective coordinate whose image contains a straight strip
descends to an embedded conformal annulus of the straight strip's modulus. -/
theorem exists_long_cylinder (hd : DifferentiableOn ℂ F (strip A B)) (hinj : InjOn F (strip A B))
    (hper : ∀ w ∈ strip A B, F (w + 2 * π * I) = F w + 2 * π * I)
    (hAB' : A' < B') (hT : strip A' B' ⊆ F '' strip A B) :
    ∃ E : ConfAnnulus ℂ, E.r₁ = Real.exp A' ∧ E.r₂ = Real.exp B' ∧
      E.mod = ENNReal.ofReal ((B' - A') / (2 * π)) ∧
      E.e '' E.dom ⊆ LiZhongQC.annulus (Real.exp A) (Real.exp B) := by
  obtain ⟨E, hr₁, hr₂, hmod, hsub, _, _⟩ :=
    exists_long_cylinder_of_periodic_flat_coordinate hd hinj hper hAB' hT (fun _ => 0) 0
      (fun _ _ => (zero_mul _).symm)
  exact ⟨E, hr₁, hr₂, hmod, hsub⟩

end Thurston
