module

public import LiZhongQC.Ch07.S26_TeichmullerUniqueness
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Normed.Affine.Convex

@[expose] public section

/-! # Regularity of the local Teichmüller change of coordinates -/

open Set Filter Function Topology Metric Complex LiZhongQC
open scoped Manifold ContDiff ComplexConjugate NNReal

namespace Thurston

/-- A continuous coordinate map whose composition with an invertible
holomorphic target coordinate is smooth is locally smooth. -/
theorem contDiffAt_of_analytic_coordinate_comp
    {F B G : ℂ → ℂ} {x : ℂ} (hF : ContinuousAt F x)
    (hB : AnalyticAt ℂ B (F x)) (hB' : deriv B (F x) ≠ 0)
    (hG : ContDiffAt ℝ 1 G x) (he : ∀ᶠ z in 𝓝 x, B (F z) = G z) :
    ContDiffAt ℝ 1 F x := by
  let C := hB.hasStrictDerivAt.localInverse B (deriv B (F x)) (F x) hB'
  have hC : AnalyticAt ℂ C (B (F x)) := hB.analyticAt_localInverse hB'
  have hCD : ContDiffAt ℝ 1 C (G x) := by
    rw [← he.self_of_nhds]
    exact hC.contDiffAt.restrict_scalars ℝ
  apply (hCD.comp x hG).congr_of_eventuallyEq
  filter_upwards [he, hF.eventually (hB.hasStrictDerivAt.eventually_left_inverse hB')] with z hz hL
  change F z = C (G z)
  rw [← hz]
  exact hL.symm

theorem contDiff_teichStretch (k : ℝ) : ContDiff ℝ 1 (teichStretch k) := by
  have hC : ContDiff ℝ 1 (conj : ℂ → ℂ) := Complex.conjCLE.contDiff
  exact (contDiff_id.add (contDiff_const.mul hC)).div_const _

/-- The cone-coordinate stretch is smooth away from its vertex. -/
theorem contDiffAt_teichStretchZero
    {k : ℝ} (hk₀ : 0 ≤ k) (hk : k < 1) (m : ℕ) {x : ℂ} (hx : x ≠ 0) :
    ContDiffAt ℝ 1 (teichStretchZero k m) x := by
  obtain ⟨A, B, hA, -, hB, hB', -, he⟩ := s26d_a_branches hk₀ hk m (Or.inr hx)
  have hF := (s26d_a_T hk₀ hk m).continuous.continuousAt (x := x)
  have hG : ContDiffAt ℝ 1 (teichStretch k ∘ A) x :=
    (contDiff_teichStretch k).contDiffAt.comp x (hA.contDiffAt.restrict_scalars ℝ)
  exact contDiffAt_of_analytic_coordinate_comp hF hB hB' hG he

/-- Positive homogeneity makes the derivative constant along each ray. -/
theorem fderiv_real_pos_homogeneous
    {F : ℂ → ℂ} (hF : ∀ x : ℂ, ∀ c : ℝ, 0 < c → F (c • x) = c • F x)
    {x : ℂ} (hx : DifferentiableAt ℝ F x) {r : ℝ} (hr : 0 < r) :
    fderiv ℝ F (r • x) = fderiv ℝ F x := by
  have he : (fun y => F (r • y)) = (fun y => r • F y) :=
    funext fun y => hF y r hr
  have h := congrArg (fun G : ℂ → ℂ => fderiv ℝ G x) he
  rw [fderiv_comp_smul, fderiv_fun_const_smul hx] at h
  exact (smul_right_injective _ hr.ne') h

/-- A continuous, degree-one positively homogeneous map that is smooth
away from the origin is globally Lipschitz. -/
theorem exists_lipschitzWith_of_real_pos_homogeneous
    {F : ℂ → ℂ} (hcont : Continuous F) (hF₀ : F 0 = 0)
    (hF : ∀ x : ℂ, ∀ c : ℝ, 0 < c → F (c • x) = c • F x)
    (hD : ∀ x : ℂ, x ≠ 0 → ContDiffAt ℝ 1 F x) :
    ∃ K : ℝ≥0, LipschitzWith K F := by
  let S := sphere (0 : ℂ) 1
  have hS : IsCompact S := isCompact_sphere _ _
  have hD' : ContDiffOn ℝ 1 F ({0}ᶜ : Set ℂ) := fun x hx => (hD x hx).contDiffWithinAt
  have hC : ContinuousOn (fderiv ℝ F) S := by
    intro x hx
    have hx₀ : x ≠ 0 := by
      have hxN : ‖x‖ = 1 := by simpa only [S, mem_sphere, dist_zero_right] using hx
      exact norm_ne_zero_iff.1 (hxN.trans_ne one_ne_zero)
    have hopen : IsOpen ({0}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
    have hS' := hD'.continuousOn_fderiv_of_isOpen hopen (by simp)
    exact (hS' x hx₀).mono (fun y hy => by
      have hyN : ‖y‖ = 1 := by simpa only [S, mem_sphere, dist_zero_right] using hy
      exact norm_ne_zero_iff.1 (hyN.trans_ne one_ne_zero))
  have hB := (hS.image_of_continuousOn hC.norm).bddAbove
  obtain ⟨M, hM⟩ := hB
  have hN (x : ℂ) (hx : x ≠ 0) : ‖fderiv ℝ F x‖ ≤ M := by
    let r := ‖x‖⁻¹
    have hr : 0 < r := inv_pos.2 (norm_pos_iff.2 hx)
    have hxS : r • x ∈ S := by
      rw [show S = sphere (0 : ℂ) 1 from rfl, mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg hr.le]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)
    rw [← fderiv_real_pos_homogeneous hF (hD x hx).differentiableAt_one hr]
    exact hM ⟨r • x, hxS, rfl⟩
  have hR := (hS.image_of_continuousOn hcont.continuousOn.norm).bddAbove
  obtain ⟨N, hN'⟩ := hR
  have hNorm (x : ℂ) : ‖F x‖ ≤ max N 0 * ‖x‖ := by
    by_cases hx : x = 0
    · simp [hx, hF₀]
    · let r := ‖x‖⁻¹
      have hr : 0 < r := inv_pos.2 (norm_pos_iff.2 hx)
      have hxS : r • x ∈ S := by
        rw [show S = sphere (0 : ℂ) 1 from rfl, mem_sphere, dist_zero_right, norm_smul,
          Real.norm_of_nonneg hr.le]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)
      have h := (hN' ⟨r • x, hxS, rfl⟩).trans (le_max_left N 0)
      change ‖F (r • x)‖ ≤ max N 0 at h
      rw [hF x r hr, norm_smul, Real.norm_of_nonneg hr.le, mul_comm] at h
      exact (div_le_iff₀ (norm_pos_iff.2 hx)).1 h
  let K : ℝ≥0 := ⟨max M (max N 0), (le_max_right N 0).trans (le_max_right _ _)⟩
  refine ⟨K, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  by_cases hz : (0 : ℂ) ∈ segment ℝ x y
  · have hxy : ‖x‖ + ‖y‖ = ‖x - y‖ := by
      simpa only [dist_eq_norm, sub_zero, zero_sub, norm_neg] using dist_add_dist_of_mem_segment hz
    rw [dist_eq_norm, dist_eq_norm, ← hxy, mul_add]
    exact (norm_sub_le _ _).trans (add_le_add
      ((hNorm x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
      ((hNorm y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))))
  · have hdx (z : ℂ) (hz' : z ∈ segment ℝ x y) : z ≠ 0 := fun h => hz (h ▸ hz')
    rw [dist_comm (F x) (F y), dist_comm x y, dist_eq_norm, dist_eq_norm]
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz' => (hD z (hdx z hz')).differentiableAt (by simp))
      (fun z hz' => (hN z (hdx z hz')).trans (le_max_left _ _))
      (convex_segment (𝕜 := ℝ) x y) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)

/-- The local cone-coordinate change of a Teichmüller map
has a global Lipschitz constant. -/
theorem exists_lipschitzWith_teichStretchZero {k : ℝ}
    (hk₀ : 0 ≤ k) (hk : k < 1) (m : ℕ) :
    ∃ K : ℝ≥0, LipschitzWith K (teichStretchZero k m) := by
  have h := teichStretchZero_localHomeomorph hk₀ hk m
  refine exists_lipschitzWith_of_real_pos_homogeneous h.1 h.2.1 ?_ fun _ hx =>
    contDiffAt_teichStretchZero hk₀ hk m hx
  intro x c hc
  exact teichStretchZero_ofReal_mul hc x

end Thurston