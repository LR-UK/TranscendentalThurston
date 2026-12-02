module

public import Thurston.Levy.SphereProjectiveFamily
public import Mathlib.Analysis.SpecialFunctions.Exp
public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine

@[expose] public section

/-! # Plumbing coordinates for a degenerating sphere transition -/

open Set Filter Matrix Topology
open scoped Matrix MatrixGroups Matrix.Norms.Elementwise

noncomputable section
namespace Thurston

/-- Translating the pole to zero in the source and the image of infinity
to zero in the target turns a Möbius transformation into (z ↦ t / z). -/
theorem mobius_smul_in_plumbing_coordinates
    (G : GL (Fin 2) ℂ) (hc : G.val 1 0 ≠ 0) {z : ℂ} (hz : z ≠ 0) :
    let A := G.val
    let p := -(A 1 1 / A 1 0)
    let q := A 0 0 / A 1 0
    let t := A 0 1 / A 1 0 - (A 0 0 / A 1 0) * (A 1 1 / A 1 0)
    G • ((p + z : ℂ) : OnePoint ℂ) = ((q + t / z : ℂ) : OnePoint ℂ) := by
  dsimp
  have hden : G.val 1 0 * (-(G.val 1 1 / G.val 1 0) + z) + G.val 1 1 =
      G.val 1 0 * z := by field_simp; ring
  rw [OnePoint.smul_some_eq_ite, hden, ite_eq_right (mul_ne_zero hc hz)]
  congr 1
  field_simp
  ring

/-- The plumbing parameter is nonzero for an invertible transition. -/
theorem mobius_plumbing_parameter_ne_zero
    (G : GL (Fin 2) ℂ) (hc : G.val 1 0 ≠ 0) :
    G.val 0 1 / G.val 1 0 - (G.val 0 0 / G.val 1 0) * (G.val 1 1 / G.val 1 0) ≠ 0 := by
  intro h
  apply G.det_ne_zero
  field_simp at h
  rw [Matrix.det_fin_two]
  linear_combination -h

/-- When normalized transition matrices converge to a nonzero multiple of
the matrix with single entry at position `(1, 0)`, both centres and the
plumbing parameter tend to zero. -/
theorem tendsto_mobius_plumbing_of_rank_one_limit
    (G : ℕ → GL (Fin 2) ℂ) (c : ℕ → ℂ) {B : Matrix (Fin 2) (Fin 2) ℂ}
    (h : Tendsto (fun n => c n • (G n).val) atTop (𝓝 B))
    (hc : ∀ n, c n ≠ 0) (hB₀₀ : B 0 0 = 0) (hB₀₁ : B 0 1 = 0)
    (hB₁₀ : B 1 0 ≠ 0) (hB₁₁ : B 1 1 = 0) :
    (∀ᶠ n in atTop, (G n).val 1 0 ≠ 0) ∧
      Tendsto (fun n => -((G n).val 1 1 / (G n).val 1 0)) atTop (𝓝 0) ∧
      Tendsto (fun n => (G n).val 0 0 / (G n).val 1 0) atTop (𝓝 0) ∧
      Tendsto (fun n => (G n).val 0 1 / (G n).val 1 0 -
        ((G n).val 0 0 / (G n).val 1 0) * ((G n).val 1 1 / (G n).val 1 0)) atTop (𝓝 0) := by
  have hEntry (i j : Fin 2) :
      Tendsto (fun n => c n * (G n).val i j) atTop (𝓝 (B i j)) := by
    have hEval : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℂ => M i j) :=
      continuous_apply_apply i j
    refine ((hEval.tendsto B).comp h).congr' (Filter.Eventually.of_forall fun n => ?_)
    change (c n • (G n).val) i j = _
    rw [Matrix.smul_apply, smul_eq_mul]
  have hNonzero : ∀ᶠ n in atTop, (G n).val 1 0 ≠ 0 := by
    filter_upwards [(hEntry 1 0).eventually (isOpen_ne.mem_nhds hB₁₀)] with n hn
    exact right_ne_zero_of_mul hn
  have hRatio (i j : Fin 2) (hBij : B i j = 0) :
      Tendsto (fun n => (G n).val i j / (G n).val 1 0) atTop (𝓝 0) := by
    have hLim := (hEntry i j).div (hEntry 1 0) hB₁₀
    rw [hBij, zero_div] at hLim
    apply hLim.congr'
    exact Filter.Eventually.of_forall fun n => mul_div_mul_left _ _ (hc n)
  have hp := hRatio 1 1 hB₁₁
  have hq := hRatio 0 0 hB₀₀
  have ht := (hRatio 0 1 hB₀₁).sub (hq.mul hp)
  exact ⟨hNonzero, by simpa using hp.neg, hq, by simpa using ht⟩


private theorem tendsto_infty_image_ratio
    (G : ℕ → GL (Fin 2) ℂ) (h :
      Tendsto (fun n => G n • (OnePoint.infty : OnePoint ℂ)) atTop (𝓝 ((0 : ℂ) : OnePoint ℂ))) :
    (∀ᶠ n in atTop, (G n).val 1 0 ≠ 0) ∧
      Tendsto (fun n => (G n).val 0 0 / (G n).val 1 0) atTop (𝓝 0) := by
  have hFinite : ∀ᶠ n in atTop, G n • (OnePoint.infty : OnePoint ℂ) ≠ OnePoint.infty := by
    have hOpen : IsOpen ({OnePoint.infty} : Set (OnePoint ℂ))ᶜ := isOpen_compl_singleton
    exact h.eventually (hOpen.mem_nhds (by simp))
  have hnz : ∀ᶠ n in atTop, (G n).val 1 0 ≠ 0 := by
    filter_upwards [hFinite] with n hn
    exact fun h0 => hn (OnePoint.smul_infty_eq_self_iff.2 h0)
  refine ⟨hnz, OnePoint.isOpenEmbedding_coe.isEmbedding.tendsto_nhds_iff.2 ?_⟩
  refine h.congr' ?_
  filter_upwards [hnz] with n hn
  change G n • (OnePoint.infty : OnePoint ℂ) =
    (((G n).val 0 0 / (G n).val 1 0 : ℂ) : OnePoint ℂ)
  rw [OnePoint.smul_infty_eq_ite, ite_eq_right hn]

/-- The collapsing forward and inverse sphere transitions give both
moving centres and the vanishing parameter in the local plumbing chart. -/
theorem tendsto_mobius_plumbing_of_collapse
    (G : ℕ → SL(2, ℂ))
    (hForward : ∀ (z : ℕ → OnePoint ℂ) {z₀ : OnePoint ℂ}, Tendsto z atTop (𝓝 z₀) →
      z₀ ≠ ((0 : ℂ) : OnePoint ℂ) →
        Tendsto (fun n => (G n : GL (Fin 2) ℂ) • z n) atTop (𝓝 ((0 : ℂ) : OnePoint ℂ)))
    (hInverse : Tendsto (fun n => ((G n)⁻¹ : GL (Fin 2) ℂ) • (OnePoint.infty : OnePoint ℂ))
      atTop (𝓝 ((0 : ℂ) : OnePoint ℂ))) :
    let A (n : ℕ) := (G n : Matrix (Fin 2) (Fin 2) ℂ)
    (∀ᶠ n in atTop, A n 1 0 ≠ 0) ∧
      Tendsto (fun n => -(A n 1 1 / A n 1 0)) atTop (𝓝 0) ∧
      Tendsto (fun n => A n 0 0 / A n 1 0) atTop (𝓝 0) ∧
      Tendsto (fun n => A n 0 1 / A n 1 0 - (A n 0 0 / A n 1 0) * (A n 1 1 / A n 1 0))
        atTop (𝓝 0) := by
  intro A
  let p (n : ℕ) := -(A n 1 1 / A n 1 0)
  let q (n : ℕ) := A n 0 0 / A n 1 0
  let t (n : ℕ) := A n 0 1 / A n 1 0 - (A n 0 0 / A n 1 0) * (A n 1 1 / A n 1 0)
  obtain ⟨hc, hq⟩ := tendsto_infty_image_ratio (fun n => G n)
    (hForward (fun _ => OnePoint.infty) tendsto_const_nhds (by simp))
  have hp' := (tendsto_infty_image_ratio (fun n => ((G n)⁻¹ : SL(2, ℂ))) hInverse).2
  have hp : Tendsto p atTop (𝓝 0) := by
    refine hp'.congr' (Eventually.of_forall fun n => ?_)
    change ((↑((G n)⁻¹) : Matrix (Fin 2) (Fin 2) ℂ) 0 0) /
      ((↑((G n)⁻¹) : Matrix (Fin 2) (Fin 2) ℂ) 1 0) = p n
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    simp [p, A, div_neg]
  have hz : Tendsto (fun n => ((p n + 1 : ℂ) : OnePoint ℂ)) atTop (𝓝 ((1 : ℂ) : OnePoint ℂ)) := by
    have hPlus : Tendsto (fun n => p n + 1) atTop (𝓝 (1 : ℂ)) := by
      simpa only [zero_add] using hp.add (tendsto_const_nhds (x := (1 : ℂ)))
    exact (OnePoint.continuous_coe.tendsto (1 : ℂ)).comp hPlus
  have hOne := hForward (fun n => ((p n + 1 : ℂ) : OnePoint ℂ)) hz (by simp)
  have hSum : Tendsto (fun n => q n + t n) atTop (𝓝 0) := by
    apply OnePoint.isOpenEmbedding_coe.isEmbedding.tendsto_nhds_iff.2
    refine hOne.congr' ?_
    filter_upwards [hc] with n hn
    change (G n : GL (Fin 2) ℂ) • ((p n + 1 : ℂ) : OnePoint ℂ) =
      ((q n + t n : ℂ) : OnePoint ℂ)
    simpa only [p, q, t, A, div_one, Matrix.SpecialLinearGroup.coe_GL_coe_matrix] using
      mobius_smul_in_plumbing_coordinates (G n : GL (Fin 2) ℂ) hn (z := 1) one_ne_zero
  have hq' : Tendsto q atTop (𝓝 0) := hq
  have ht : Tendsto t atTop (𝓝 0) := by
    simpa only [sub_zero, add_sub_cancel_left] using hSum.sub hq'
  exact ⟨hc, hp, hq', ht⟩


/-- For two coordinates on the same neck, the target coordinate is exactly
the plumbing parameter divided by the source coordinate. -/
theorem mobius_plumbing_coordinates_of_eq
    (G : GL (Fin 2) ℂ) (hc : G.val 1 0 ≠ 0) (z w : ℂ) :
    let A := G.val
    let p := -(A 1 1 / A 1 0)
    let q := A 0 0 / A 1 0
    let t := A 0 1 / A 1 0 - (A 0 0 / A 1 0) * (A 1 1 / A 1 0)
    G • ((p + z : ℂ) : OnePoint ℂ) = ((q + w : ℂ) : OnePoint ℂ) →
      z ≠ 0 ∧ w = t / z := by
  intro A p q t h
  have hz : z ≠ 0 := by
    intro h0
    have hPole : G • ((p : ℂ) : OnePoint ℂ) = OnePoint.infty := by
      apply OnePoint.smul_some_eq_infty_iff.2
      dsimp [p, A]
      field_simp
      ring
    have he : (OnePoint.infty : OnePoint ℂ) = ((q + w : ℂ) : OnePoint ℂ) := by
      rwa [h0, add_zero, hPole] at h
    exact OnePoint.infty_ne_coe _ he
  have he := mobius_smul_in_plumbing_coordinates G hc hz
  change G • ((p + z : ℂ) : OnePoint ℂ) = ((q + t / z : ℂ) : OnePoint ℂ) at he
  exact ⟨hz, add_left_cancel (OnePoint.coe_injective (h.symm.trans he))⟩

/-- Requiring both coordinates to lie inside their trimmed neck discs is
equivalent to the annulus inequalities in the first coordinate. -/
theorem plumbing_trimmed_norm_iff
    {t z w : ℂ} (hz : z ≠ 0) (hw : w = t / z) {c T : ℝ} (hc : 0 < c) :
    (‖z‖ < c / Real.exp T ∧ ‖w‖ < c / Real.exp T) ↔
      (Real.exp T * (‖t‖ / c) < ‖z‖ ∧ ‖z‖ < c / Real.exp T) := by
  have hqp : 0 < c / Real.exp T := div_pos hc (Real.exp_pos _)
  rw [hw, norm_div, div_lt_iff₀ (norm_pos_iff.2 hz), mul_comm (c / Real.exp T) ‖z‖, ← div_lt_iff₀ hqp]
  rw [div_div_eq_mul_div, mul_comm ‖t‖, mul_div_assoc, and_comm]

end Thurston
