module

public import Thurston.Cylinder.CylinderData

@[expose] public section

/-! # Rescaling a flat cylinder without changing its embedded annulus -/

open Set Function Complex Filter Topology LiZhongQC
open scoped ENNReal Manifold ContDiff
noncomputable section

namespace Thurston

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- Multiplying a quadratic differential by a positive square scales
the two strip lengths by the same factor. -/
theorem FlatCylChart.exists_rescale {q : X → ℂ → ℂ} (D : FlatCylChart q)
    {a : ℝ} (ha : 0 < a) :
    ∃ E : FlatCylChart (((a : ℂ) ^ 2) • q),
      E.w = a * D.w ∧ E.ℓ = a * D.ℓ ∧
      E.annulus.image = D.annulus.image ∧ E.annulus.mod = D.annulus.mod := by
  let A : ℂ := a
  have hA : A ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  let L (z : ℂ) : ℂ := z / A
  have hLIm (z : ℂ) : (L z).im = z.im / a := by
    simp [L, A, div_eq_mul_inv, mul_im, ← Complex.ofReal_inv]
  have hL (z : ℂ) : L z ∈ flatStrip D.w ↔ z ∈ flatStrip (a * D.w) := by
    change (0 < (L z).im ∧ (L z).im < D.w) ↔ (0 < z.im ∧ z.im < a * D.w)
    rw [hLIm, div_pos_iff_of_pos_right ha, div_lt_iff₀ ha, mul_comm D.w]
  have hc (z : ℂ) : ContinuousAt L z := (continuous_id.div_const _).continuousAt
  have hAnal (z : ℂ) : AnalyticAt ℂ L z := analyticAt_id.div_const
  have hD (z : ℂ) : deriv L z = A⁻¹ := by
    simp [L, div_eq_mul_inv]
  have hPer (z : ℂ) (hz : z ∈ flatStrip (a * D.w)) :
      (D.F ∘ L) (z + (a * D.ℓ : ℝ)) = (D.F ∘ L) z := by
    have h : L (z + (a * D.ℓ : ℝ)) = L z + D.ℓ := by
      simp only [L, Complex.ofReal_mul, add_div, ← show A = (a : ℂ) from rfl]
      rw [mul_comm A, mul_div_cancel_right₀ _ hA]
    exact (congrArg D.F h).trans (D.per _ ((hL _).2 hz))
  have hi (z : ℂ) (hz : z ∈ flatStrip (a * D.w)) (z' : ℂ)
      (hz' : z' ∈ flatStrip (a * D.w)) (he : (D.F ∘ L) z = (D.F ∘ L) z') :
      ∃ n : ℤ, z' = z + n * ((a * D.ℓ : ℝ) : ℂ) := by
    obtain ⟨n, hn⟩ := D.inj _ ((hL _).2 hz) _ ((hL _).2 hz') he
    refine ⟨n, ?_⟩
    have h := congrArg (fun u : ℂ => u * A) hn
    change z' / A * A = (z / A + n * (D.ℓ : ℂ)) * A at h
    rw [add_mul, div_mul_cancel₀ _ hA, div_mul_cancel₀ _ hA] at h
    rw [Complex.ofReal_mul]
    linear_combination h
  have hvert : IsVerticalCylinderChart ((A ^ 2) • q) (D.F ∘ L) (a * D.w) := by
    intro z hz
    obtain ⟨hF, hAn, hQD⟩ := D.vert (L z) ((hL _).2 hz)
    refine ⟨hF.comp (hc z), hAn.comp (hAnal z), ?_⟩
    filter_upwards [(hc z).tendsto.eventually hQD,
      (hc z).tendsto.eventually hAn.eventually_analyticAt] with u hu huA
    let G (v : ℂ) := chartAt ℂ (D.F (L z)) (D.F v)
    change q (D.F (L z)) (G (L u)) * deriv G (L u) ^ 2 = -1 at hu
    change (A ^ 2 * q (D.F (L z)) (G (L u))) * deriv (G ∘ L) u ^ 2 = -1
    rw [deriv_comp u huA.differentiableAt (hAnal u).differentiableAt, hD, mul_pow]
    calc A ^ 2 * q (D.F (L z)) (G (L u)) * (deriv G (L u) ^ 2 * A⁻¹ ^ 2) =
        (A ^ 2 * A⁻¹ ^ 2) * (q (D.F (L z)) (G (L u)) * deriv G (L u) ^ 2) := by ring
      _ = -1 := by rw [← mul_pow, mul_inv_cancel₀ hA, one_pow, one_mul, hu]
  let E : FlatCylChart ((A ^ 2) • q) :=
    ⟨D.F ∘ L, a * D.w, a * D.ℓ, mul_pos ha D.hw, mul_pos ha D.hℓ, hPer, hi, hvert⟩
  refine ⟨E, rfl, rfl, ?_, ?_⟩
  · rw [E.image_annulus, D.image_annulus]
    change (D.F ∘ L) '' flatStrip (a * D.w) = D.F '' flatStrip D.w
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨L z, (hL z).2 hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      have h : L (z * A) = z := mul_div_cancel_right₀ _ hA
      exact ⟨z * A, (hL _).1 (by rwa [h]), congrArg D.F h⟩
  · rw [E.mod_annulus, D.mod_annulus]
    change ENNReal.ofReal ((a * D.w) / (a * D.ℓ)) = ENNReal.ofReal (D.w / D.ℓ)
    rw [mul_div_mul_left _ _ ha.ne']

end Thurston
