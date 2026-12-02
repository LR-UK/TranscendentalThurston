module

public import Thurston.Levy.FlatStripTransition
public import Thurston.Levy.LongCylinderExitGeometry

@[expose] public section

/-! # Separation of overlapping transverse flat cylinders -/

open Set Filter Topology Complex LiZhongQC
open scoped Manifold ContDiff ENNReal
noncomputable section

namespace Thurston

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X]

/-- Two differently directed unit-scale flat charts that meet have
the transverse width of the second bounded by the circumference of
the first. An affine crossing of a wider strip would identify two
points that cannot differ by a horizontal period. -/
theorem FlatCylChart.width_le_circumference_of_transverse_inter
    {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q) {v w : ℂ} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hvw : v ≠ w) (D : FlatCylChart (v • q)) (E : FlatCylChart (w • q))
    (hi : (D.annulus.image ∩ E.annulus.image).Nonempty) :
    E.w ≤ D.ℓ := by
  rw [D.image_annulus, E.image_annulus] at hi
  obtain ⟨x, ⟨z₀, h₀, hx₀⟩, z₁, h₁, hx₁⟩ := hi
  obtain ⟨c, hc, hLocal⟩ := D.exists_eventuallyEq_affine_transition hq E h₀ h₁ (hx₀.trans hx₁.symm)
  have hNormSq : ‖c‖ ^ 2 = 1 := by
    simpa only [norm_mul, norm_pow, hv, hw, one_mul] using congrArg norm hc
  have hNorm : ‖c‖ = 1 := by nlinarith [norm_nonneg c]
  have hb : c.im ≠ 0 := by
    intro he
    have hz : c = (c.re : ℂ) := by apply Complex.ext <;> simp [he]
    have hRealSq : c.re ^ 2 = 1 := by
      have h := hNormSq
      rw [hz, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
      exact h
    have hcs : c ^ 2 = 1 := by rw [hz, ← Complex.ofReal_pow, hRealSq, Complex.ofReal_one]
    exact hvw (by simpa only [hcs, mul_one] using hc)
  let T : ℂ →ᵃ[ℝ] ℂ :=
    { toFun := fun z => z₁ + c * (z - z₀)
      linear := ((LinearMap.mulLeft ℂ c).restrictScalars ℝ)
      map_vadd' := by
        intro z u
        change z₁ + c * (u + z - z₀) = c * u + (z₁ + c * (z - z₀))
        ring }
  have hTc : Continuous T := by
    change Continuous fun z : ℂ => z₁ + c * (z - z₀)
    fun_prop
  let O := flatStrip D.w ∩ T ⁻¹' flatStrip E.w
  have hO : IsOpen O := (isOpen_flatStrip D.w).inter ((isOpen_flatStrip E.w).preimage hTc)
  have hOc : IsPreconnected O :=
    ((convex_flatStrip D.w).inter ((convex_flatStrip E.w).affine_preimage T)).isPreconnected
  have hT₀ : T z₀ = z₁ := by change z₁ + c * (z₀ - z₀) = z₁; simp
  have hIn : z₀ ∈ O := ⟨h₀, show T z₀ ∈ flatStrip E.w by rwa [hT₀]⟩
  have hNat (z : ℂ) (hz : z ∈ O) : s26v_a_IsNatAt (-(v • q)) (E.F ∘ T) z := by
    obtain ⟨hC, d, hD, hqD⟩ := E.natural_neg_at hz.2
    have hT : HasDerivAt (fun u : ℂ => T u) c z := by
      simpa [T] using (((hasDerivAt_id z).sub_const z₀).const_mul c).const_add z₁
    refine ⟨hC.comp hT.continuousAt, d * c, hD.comp z hT, ?_⟩
    change -(v * q (E.F (T z)) (chartAt ℂ (E.F (T z)) (E.F (T z)))) * (d * c) ^ 2 = 1
    calc
      _ = -((v * c ^ 2) * q (E.F (T z)) (chartAt ℂ (E.F (T z)) (E.F (T z)))) * d ^ 2 := by ring
      _ = 1 := by rw [hc]; exact hqD
  have hf : ∃ᶠ z in 𝓝[≠] z₀, D.F z = (E.F ∘ T) z :=
    (hLocal.filter_mono nhdsWithin_le_nhds).frequently
  have hEq := s26v_a_natAt_eqOn
    ((holQuadDiffSubmodule _).neg_mem ((holQuadDiffSubmodule _).smul_mem v hq))
    hO hOc (fun z hz => D.natural_neg_at hz.1) hNat hIn hf
  have hWidth : E.w ≤ |c.im| * D.ℓ := by
    by_contra! hWide
    have habs : |c.im * D.ℓ| < E.w := by rwa [abs_mul, abs_of_pos D.hℓ]
    obtain ⟨hL, hU⟩ := abs_lt.1 habs
    let t := ((E.w - c.im * D.ℓ) / 2 - z₁.im) / c.im
    let z := z₀ + (t : ℂ)
    have hz : z ∈ flatStrip D.w := by
      change z₀ + (t : ℂ) ∈ flatStrip D.w
      exact flatStrip_add_real h₀ t
    have hz' := flatStrip_add_real hz D.ℓ
    have hIm : (T z).im = (E.w - c.im * D.ℓ) / 2 := by
      change (z₁ + c * ((z₀ + (t : ℂ)) - z₀)).im = _
      rw [add_sub_cancel_left, add_im, mul_im, ofReal_im, ofReal_re]
      dsimp [t]
      field_simp [hb] <;> ring
    have hImAdd : (T (z + D.ℓ)).im = (T z).im + c.im * D.ℓ := by
      have he : T (z + D.ℓ) = T z + c * (D.ℓ : ℂ) := by
        change z₁ + c * (z + D.ℓ - z₀) = (z₁ + c * (z - z₀)) + c * D.ℓ
        ring
      rw [he, add_im, mul_im, ofReal_im, ofReal_re]
      ring
    have hu : T z ∈ flatStrip E.w := by
      change 0 < (T z).im ∧ (T z).im < E.w
      rw [hIm]
      constructor <;> linarith
    have hu' : T (z + D.ℓ) ∈ flatStrip E.w := by
      change 0 < (T (z + D.ℓ)).im ∧ (T (z + D.ℓ)).im < E.w
      rw [hImAdd, hIm]
      constructor <;> linarith
    have hImEq : E.F (T z) = E.F (T (z + D.ℓ)) := by
      exact (hEq (show z ∈ O from ⟨hz, hu⟩)).symm.trans
        ((D.per z hz).symm.trans (hEq (show z + D.ℓ ∈ O from ⟨hz', hu'⟩)))
    obtain ⟨n, hn⟩ := E.inj (T z) hu (T (z + D.ℓ)) hu' hImEq
    have h := congrArg Complex.im hn
    have h' : (T z).im + c.im * D.ℓ = (T z).im := by
      simpa only [hImAdd, add_im, mul_im, ofReal_im, intCast_im, mul_zero, zero_mul, add_zero] using h
    exact (mul_ne_zero hb D.hℓ.ne') (add_left_cancel (h'.trans (add_zero _).symm))
  calc E.w ≤ |c.im| * D.ℓ := hWidth
    _ ≤ 1 * D.ℓ := mul_le_mul_of_nonneg_right ((abs_im_le_norm c).trans_eq hNorm) D.hℓ.le
    _ = D.ℓ := one_mul _

/-- The modulus product of overlapping transverse unit-scale
cylinders is at most one. -/
theorem FlatCylChart.mod_mul_mod_le_one_of_transverse_inter
    {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q) {v w : ℂ} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hvw : v ≠ w) (D : FlatCylChart (v • q)) (E : FlatCylChart (w • q))
    (hi : (D.annulus.image ∩ E.annulus.image).Nonempty) :
    D.annulus.mod * E.annulus.mod ≤ 1 := by
  have hE := D.width_le_circumference_of_transverse_inter hq hv hw hvw E hi
  have hD := E.width_le_circumference_of_transverse_inter hq hw hv hvw.symm D
    (inter_comm _ _ ▸ hi)
  have hm : D.w / D.ℓ * (E.w / E.ℓ) ≤ 1 := by
    rw [div_mul_div_comm]
    exact (div_le_one (mul_pos D.hℓ E.hℓ)).2 (by
      calc D.w * E.w ≤ E.ℓ * D.ℓ := mul_le_mul hD hE E.hw.le E.hℓ.le
        _ = D.ℓ * E.ℓ := mul_comm _ _)
  rw [D.mod_annulus, E.mod_annulus, ← ENNReal.ofReal_mul (div_nonneg D.hw.le D.hℓ.le),
    ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal hm

/-- On the same punctured surface two maximal unit-scale flat
cylinders of modulus greater than one have equal or disjoint images. -/
theorem FlatCylChart.image_eq_or_disjoint_of_one_lt_mod
    {P : Finset X} {π : ℂ → X} (hπ : MS.IsHoloDiscCover (P : Set X) π)
    {q : puncturedOpens P → ℂ → ℂ} (hq : IsHolQuadDiff q)
    {v w : ℂ} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (D : FlatCylChart (v • q)) (E : FlatCylChart (w • q)) (hD : D.IsMaximal) (hE : E.IsMaximal)
    (hModD : 1 < D.annulus.mod) (hModE : 1 < E.annulus.mod) :
    D.annulus.image = E.annulus.image ∨ Disjoint D.annulus.image E.annulus.image := by
  by_cases hDisj : Disjoint D.annulus.image E.annulus.image
  · exact Or.inr hDisj
  · have hMeet : (D.annulus.image ∩ E.annulus.image).Nonempty :=
      Set.nonempty_iff_ne_empty.2 ((not_congr Set.disjoint_iff_inter_eq_empty).1 hDisj)
    by_cases h : v = w
    · subst w
      exact Or.inl (D.image_eq_of_inter_of_disc_cover hπ ((holQuadDiffSubmodule _).smul_mem v hq)
        E hD hE hMeet)
    · have hM := D.mod_mul_mod_le_one_of_transverse_inter hq hv hw h E hMeet
      have hLe : D.annulus.mod ≤ D.annulus.mod * E.annulus.mod := by
        simpa only [mul_one] using mul_le_mul' (le_refl D.annulus.mod) hModE.le
      exact (hModD.not_ge (hLe.trans hM)).elim

/-- At a threshold greater than one, a maximal cylinder on the
threshold has disjoint image from any maximal cylinder strictly above it. -/
theorem disjoint_maximal_unitCylinders_of_threshold
    {P : Finset X} {π : ℂ → X} (hπ : MS.IsHoloDiscCover (P : Set X) π)
    {q : puncturedOpens P → ℂ → ℂ} (hq : IsHolQuadDiff q)
    {v w : ℂ} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (D : FlatCylChart (v • q)) (E : FlatCylChart (w • q)) (hD : D.IsMaximal) (hE : E.IsMaximal)
    {K : ℝ≥0∞} (hK : 1 < K) (hModD : D.annulus.mod = K) (hModE : K < E.annulus.mod) :
    Disjoint D.annulus.image E.annulus.image := by
  rcases D.image_eq_or_disjoint_of_one_lt_mod hπ hq hv hw E hD hE (hModD.symm ▸ hK)
    (hK.trans hModE) with h | h
  · exact (hModE.ne' ((ConfAnnulus.mod_eq_of_image_eq h).symm.trans hModD)).elim
  · exact h

end Thurston

