module

public import Thurston.Levy.FlatClosedChain
public import Thurston.Cylinder.CylinderData
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section

/-! # A regular flat cylinder cannot lie in the holomorphic uniformizing disc -/

open Set Complex Filter Topology LiZhongQC
open scoped Manifold ContDiff
noncomputable section

namespace Thurston

/-- The middle closed leaf of an embedded flat strip gives a regular
flat monogon if the entire strip lies in a disc with holomorphic
coefficient. Thus such an embedding in the disc cannot occur. -/
theorem no_flatCylinder_in_holomorphic_disc
    {q : ℂ → ℂ → ℂ} (hφ : DifferentiableOn ℂ (fun z => q z z) unitDisc)
    (D : FlatCylChart q) (hImage : D.F '' flatStrip D.w ⊆ unitDisc) :
    False := by
  let φ (z : ℂ) := q z z
  let z₀ : ℂ := (D.w / 2 : ℝ) * I
  let L (z : ℂ) := z₀ + (D.ℓ : ℂ) * z
  let c (t : ℝ) := D.F (L t)
  have hL (t : ℝ) : L t ∈ flatStrip D.w := by
    change 0 < (L t).im ∧ (L t).im < D.w
    simp only [L, z₀, add_im, mul_im, ofReal_re, ofReal_im, I_im, I_re,
      mul_one, mul_zero, zero_mul, add_zero]
    constructor <;> linarith [D.hw]
  have hFa (z : ℂ) (hz : z ∈ flatStrip D.w) : AnalyticAt ℂ D.F z := by
    simpa [chartAt_complex] using (D.vert z hz).2.1
  have hC (z : ℂ) (hz : z ∈ flatStrip D.w) :
      φ (D.F z) * deriv D.F z ^ 2 = -1 := by
    simpa [φ, chartAt_complex] using (D.vert z hz).2.2.self_of_nhds
  have hLc (z : ℂ) : HasDerivAt L (D.ℓ : ℂ) z := by
    simpa [L] using (((hasDerivAt_id z).const_mul (D.ℓ : ℂ)).const_add z₀)
  have hLd (z : ℂ) : AnalyticAt ℂ L z := analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have hc (t : ℝ) : HasDerivAt c (deriv D.F (L t) * (D.ℓ : ℂ)) t :=
    ((hFa (L t) (hL t)).differentiableAt.hasDerivAt.comp (t : ℂ) (hLc t)).comp_ofReal
  have hsmooth (t : ℝ) : ContDiffAt ℝ 1 c t := by
    have h := (hFa (L t) (hL t)).comp (hLd (t : ℂ))
    have hSmooth : ContDiffAt ℂ 1 (D.F ∘ L) (t : ℂ) := h.contDiffAt
    exact (hSmooth.restrict_scalars ℝ).comp t Complex.ofRealCLM.contDiff.contDiffAt
  have hW (t : ℝ) : φ (c t) * deriv c t ^ 2 = -((D.ℓ : ℂ) ^ 2) := by
    rw [(hc t).deriv, mul_pow, ← mul_assoc]
    change (φ (D.F (L t)) * deriv D.F (L t) ^ 2) * (D.ℓ : ℂ) ^ 2 = _
    rw [hC _ (hL t), neg_one_mul]
  have hWne (t : ℝ) : φ (c t) * deriv c t ^ 2 ≠ 0 := by
    rw [hW]
    exact neg_ne_zero.2 (pow_ne_zero 2 (Complex.ofReal_ne_zero.2 D.hℓ.ne'))
  have hVert : IsVerticalArc φ c 0 1 := by
    intro t ht
    have h := mul_ne_zero_iff.1 (hWne t)
    refine ⟨(hc t).differentiableAt, ?_, h.1, ?_, ?_⟩
    · intro hz
      exact h.2 (by simp [hz])
    · rw [hW, ← Complex.ofReal_pow, ← Complex.ofReal_neg, Complex.ofReal_im]
    · rw [hW, ← Complex.ofReal_pow, ← Complex.ofReal_neg, Complex.ofReal_re]
      exact neg_lt_zero.2 (pow_pos D.hℓ 2)
  have hPer (t : ℝ) : c (t + 1) = c t := by
    have he : L ((t + 1 : ℝ) : ℂ) = L t + D.ℓ := by
      simp only [L, Complex.ofReal_add, Complex.ofReal_one]
      ring
    change D.F (L ((t + 1 : ℝ) : ℂ)) = D.F (L t)
    rw [he, D.per _ (hL t)]
  have hDerPer : deriv c 1 = deriv c 0 := by
    have hAt : HasDerivAt c (deriv c 1) (0 + 1 : ℝ) := by
      simpa only [zero_add] using (hc 1).differentiableAt.hasDerivAt
    have hd' := hAt.comp_add_const (0 : ℝ) 1
    have hEq : (fun t => c (t + 1)) =ᶠ[𝓝 (0 : ℝ)] c := Eventually.of_forall hPer
    exact (((hd'.congr_of_eventuallyEq hEq.symm).deriv)).symm
  have hInj : InjOn c (Ico 0 1) := by
    intro s hs t ht he
    obtain ⟨n, hn⟩ := D.inj (L s) (hL s) (L t) (hL t) he
    have h := congrArg Complex.re hn
    have h' : D.ℓ * t = D.ℓ * s + (n : ℝ) * D.ℓ := by
      simpa [L, z₀, Complex.add_re, Complex.mul_re] using h
    have hst : t = s + (n : ℝ) := (mul_left_cancel₀ D.hℓ.ne') (by linarith)
    have hn₁ : (-1 : ℤ) < n := by exact_mod_cast (show (-1 : ℝ) < (n : ℝ) by linarith [hs.2, ht.1])
    have hn₂ : n < (1 : ℤ) := by exact_mod_cast (show (n : ℝ) < 1 by linarith [hs.1, ht.2])
    have hn₃ : n = 0 := by omega
    simpa [hn₃] using hst.symm
  have hDiff0 := (hc 0).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) _
    (by simp))
  have hDiff1 := (hc 1).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) _
    (by simp))
  have hTan : derivWithin c (Icc 0 1) 0 ≠ 0 := by
    rw [hDiff0, ← (hc 0).deriv]
    intro hz
    exact (hWne 0) (by simp [hz])
  have hPerTan : derivWithin c (Icc 0 1) 1 = derivWithin c (Icc 0 1) 0 := by
    rw [hDiff1, hDiff0, ← (hc 1).deriv, ← (hc 0).deriv]
    exact hDerPer
  exact no_closed_regular_phi_straight_arc hφ c (horizontal_vertical_isPhiStraight.2 hVert)
    (fun t _ => (hsmooth t).contDiffWithinAt)
    (by rintro x ⟨t, _, rfl⟩; exact hImage ⟨L t, hL t, rfl⟩)
    (by simpa only [zero_add] using hPer 0) hInj hTan hPerTan

end Thurston
