module

public import Thurston.MS.CorrectionDisplacement
public import Thurston.MS.DiscSolution
public import Thurston.MS.InverseContinuity

@[expose] public section

/-! # The Beltrami path `a_t` of a q.c. self-map of the disc

Let `F` be a `K`-q.c. homeomorphism of the closed disc (`IsQCDiscHomeo K F`) with dilatation
`μ = μ_F`, so `‖μ‖ ≤ k = (K-1)/(K+1)` a.e. For complex `t` with `‖t‖ < (K+1)/K` the coefficient
`t μ` is bounded by `k₁ = (K-1)/K < 1`; `beltramiPath F t` is a disc-normalised solution for
`t μ` (fixing `1, i, -1`), and `beltramiPathBar F t` is its homeomorphic extension to the closed
disc.

* `isQCDiscHomeo_beltramiPathBar`: `ã_t` is a `K₁`-q.c. homeomorphism of the closed disc,
  `K₁ = (1 + k₁)/(1 - k₁)`.
* `beltramiPathBar_zero`, `beltramiPathBar_one`: `ã_0 = id` and, if `F` fixes the unit circle
  pointwise, `ã_1 = F` on the closed disc (uniqueness of disc-normalised solutions).
* `continuousOn_beltramiPathBar`: `(t, z) ↦ ã_t z` is jointly continuous on
  `[0,1] × closedBall 0 1`. Pointwise continuity in `t` on the open disc is Li–Zhong's
  Theorem 13.8; the family is uniformly Hölder on the closed disc (Mori's theorem for the
  normalised maps `g_{c_t} ∘ ã_t`, with `c_t = ã_t 0` in a compact subset of the open disc).
-/

open Complex Set Metric Filter Topology LiZhongQC MeasureTheory

noncomputable section

namespace Thurston.MS

/-- A disc-normalised solution for the coefficient `t μ_F`. -/
def beltramiPath (F : ℂ → ℂ) (t : ℂ) : ℂ → ℂ :=
  Classical.epsilon fun f => IsDiscNormalizedSolution f (fun z => t * complexDilatation F z)

/-- A homeomorphic extension of `beltramiPath F t` to the closure of the disc in `ℂ̄`. -/
def beltramiPathExt (F : ℂ → ℂ) (t : ℂ) : ExtPlane → ExtPlane :=
  Classical.epsilon fun H => IsHomeoExtension (beltramiPath F t) unitDisc unitDisc H

/-- The closed-disc version `ã_t` of `beltramiPath F t`. -/
def beltramiPathBar (F : ℂ → ℂ) (t : ℂ) (z : ℂ) : ℂ := abR_t_fin (beltramiPathExt F t) z

/-! ### Generalities -/

theorem IsQCDiscHomeo.one_le {K : ℝ} {a : ℂ → ℂ} (ha : IsQCDiscHomeo K a) : 1 ≤ K :=
  ha.2.2.2.2.2.1

theorem IsQCDiscHomeo.norm_le_one {K : ℝ} {a : ℂ → ℂ} (ha : IsQCDiscHomeo K a) {z : ℂ}
    (hz : ‖z‖ ≤ 1) : ‖a z‖ ≤ 1 :=
  mem_closedBall_zero_iff.1 (ha.2.2.1 ▸ mem_image_of_mem a (mem_closedBall_zero_iff.2 hz))

theorem IsQCDiscHomeo.norm_lt_one {K : ℝ} {a : ℂ → ℂ} (ha : IsQCDiscHomeo K a) {z : ℂ}
    (hz : ‖z‖ < 1) : ‖a z‖ < 1 :=
  mem_ball_zero_iff.1 (ha.2.2.2.1 ▸ mem_image_of_mem a (mem_ball_zero_iff.2 hz))

/-- Two maps continuous on the closed disc that agree on the open disc agree on the closed
disc. -/
theorem eqOn_closedBall_of_eqOn_ball {f g : ℂ → ℂ} (hf : ContinuousOn f (closedBall 0 1))
    (hg : ContinuousOn g (closedBall 0 1)) (h : EqOn f g (ball 0 1)) :
    EqOn f g (closedBall 0 1) :=
  h.of_subset_closure hf hg ball_subset_closedBall (closure_ball (0 : ℂ) one_ne_zero).ge

/-- Disc automorphisms with `‖a‖ < 1` are Lipschitz on the closed disc. -/
theorem norm_diskAut_sub_le {a x y : ℂ} (ha : ‖a‖ < 1) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖diskAut a x - diskAut a y‖ ≤ 2 / (1 - ‖a‖) ^ 2 * ‖x - y‖ := by
  have hpos : 0 < 1 - ‖a‖ := by linarith
  have hne : 1 - ‖a‖ ≠ 0 := hpos.ne'
  have hd : ∀ w : ℂ, ‖w‖ ≤ 1 → 1 - ‖a‖ ≤ ‖(1 : ℂ) - star a * w‖ := fun w hw => by
    have h := norm_sub_norm_le (1 : ℂ) (star a * w)
    rw [norm_one, norm_mul, norm_star] at h
    nlinarith [mul_le_mul_of_nonneg_left hw (norm_nonneg a)]
  have hN : ‖(1 : ℂ) - star a * a‖ ≤ 2 := by
    calc ‖(1 : ℂ) - star a * a‖ ≤ ‖(1 : ℂ)‖ + ‖star a * a‖ := norm_sub_le _ _
      _ ≤ 2 := by rw [norm_one, norm_mul, norm_star]; nlinarith [norm_nonneg a]
  rw [diskAut_sub_diskAut a x y ha hx hy, norm_div, norm_mul, norm_mul]
  have hA := hd x hx
  have hB := hd y hy
  have hAB : (1 - ‖a‖) ^ 2 ≤ ‖(1 : ℂ) - star a * x‖ * ‖(1 : ℂ) - star a * y‖ := by
    rw [sq]; exact mul_le_mul hA hB hpos.le (by linarith)
  have hABpos : 0 < ‖(1 : ℂ) - star a * x‖ * ‖(1 : ℂ) - star a * y‖ :=
    lt_of_lt_of_le (by positivity) hAB
  rw [div_le_iff₀ hABpos]
  have hxy := norm_nonneg (x - y)
  calc ‖(1 : ℂ) - star a * a‖ * ‖x - y‖ ≤ 2 * ‖x - y‖ := by gcongr
    _ = 2 / (1 - ‖a‖) ^ 2 * ‖x - y‖ * (1 - ‖a‖) ^ 2 := by field_simp
    _ ≤ 2 / (1 - ‖a‖) ^ 2 * ‖x - y‖ *
          (‖(1 : ℂ) - star a * x‖ * ‖(1 : ℂ) - star a * y‖) := by gcongr

/-! ### The path -/

section Path

variable {K : ℝ} {F : ℂ → ℂ} (hF : IsQCDiscHomeo K F)
include hF

theorem isBeltramiCoeff_dilatation :
    IsBeltramiCoeff (complexDilatation F) unitDisc ((K - 1) / (K + 1)) :=
  (thm10_2_genHomeoSolution_of_isKQC hF.2.2.2.2).1

theorem kOne_nonneg : 0 ≤ (K - 1) / K :=
  div_nonneg (by linarith [hF.one_le]) (by linarith [hF.one_le])

theorem kOne_lt_one : (K - 1) / K < 1 :=
  (div_lt_one (by linarith [hF.one_le])).2 (by linarith)

theorem isBeltramiCoeff_smul_dilatation {t : ℂ} (ht : ‖t‖ < (K + 1) / K) :
    IsBeltramiCoeff (fun z => t * complexDilatation F z) unitDisc ((K - 1) / K) := by
  have hK := hF.one_le
  have hK0 : K ≠ 0 := by linarith
  have hK1 : K + 1 ≠ 0 := by linarith
  obtain ⟨hm, hb⟩ := isBeltramiCoeff_dilatation hF
  refine ⟨hm.const_mul t, ?_⟩
  filter_upwards [hb] with z hz
  show ‖t * complexDilatation F z‖ ≤ _
  rw [norm_mul]
  calc ‖t‖ * ‖complexDilatation F z‖ ≤ (K + 1) / K * ((K - 1) / (K + 1)) :=
        mul_le_mul ht.le hz (norm_nonneg _) (div_nonneg (by linarith) (by linarith))
    _ = (K - 1) / K := by field_simp

theorem isDiscNormalizedSolution_beltramiPath {t : ℂ} (ht : ‖t‖ < (K + 1) / K) :
    IsDiscNormalizedSolution (beltramiPath F t) (fun z => t * complexDilatation F z) := by
  obtain ⟨f, hf, -⟩ := exists_discNormalizedSolution (kOne_nonneg hF) (kOne_lt_one hF)
    (isBeltramiCoeff_smul_dilatation hF ht)
  exact Classical.epsilon_spec (p := fun f =>
    IsDiscNormalizedSolution f (fun z => t * complexDilatation F z)) ⟨f, hf⟩

theorem isHomeoExtension_beltramiPathExt {t : ℂ} (ht : ‖t‖ < (K + 1) / K) :
    IsHomeoExtension (beltramiPath F t) unitDisc unitDisc (beltramiPathExt F t) := by
  obtain ⟨H, hH, -⟩ := (isDiscNormalizedSolution_beltramiPath hF ht).2.2.2
  exact Classical.epsilon_spec (p := fun H =>
    IsHomeoExtension (beltramiPath F t) unitDisc unitDisc H) ⟨H, hH⟩

theorem beltramiPathBar_eq {t : ℂ} (ht : ‖t‖ < (K + 1) / K) {z : ℂ} (hz : ‖z‖ < 1) :
    beltramiPathBar F t z = beltramiPath F t z :=
  abR_t_fin_eq (isHomeoExtension_beltramiPathExt hF ht) (mem_ball_zero_iff.2 hz)

/-- `ã_t` is a `K₁`-q.c. homeomorphism of the closed disc, `K₁ = (1 + k₁)/(1 - k₁)`,
`k₁ = (K-1)/K`. -/
theorem isQCDiscHomeo_beltramiPathBar {t : ℂ} (ht : ‖t‖ < (K + 1) / K) :
    IsQCDiscHomeo ((1 + (K - 1) / K) / (1 - (K - 1) / K)) (beltramiPathBar F t) := by
  have hE := isHomeoExtension_beltramiPathExt hF ht
  have hsol := isDiscNormalizedSolution_beltramiPath hF ht
  have himg : beltramiPath F t '' unitDisc = unitDisc := hsol.2.1
  have heq : EqOn (beltramiPathBar F t) (beltramiPath F t) (ball 0 1) := fun z hz =>
    beltramiPathBar_eq hF ht (mem_ball_zero_iff.1 hz)
  refine ⟨abR_t_fin_continuousOn hE, abR_t_fin_injOn hE, ?_, ?_, ?_⟩
  · refine Subset.antisymm ?_ fun w hw => ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact mem_closedBall_zero_iff.2 (abR_t_fin_spec hE (mem_closedBall_zero_iff.1 hz)).2
    · obtain ⟨z, hz, hzw⟩ := abR_t_fin_surj hE (mem_closedBall_zero_iff.1 hw)
      exact ⟨z, mem_closedBall_zero_iff.2 hz, hzw⟩
  · rw [heq.image_eq]; exact himg
  · exact ad_isKQC_congr (abQ_isKQC (kOne_nonneg hF) (kOne_lt_one hF)
      (isBeltramiCoeff_smul_dilatation hF ht) hsol) heq

theorem kOne_quot_pos : 0 < (1 + (K - 1) / K) / (1 - (K - 1) / K) :=
  div_pos (by linarith [kOne_nonneg hF]) (by linarith [kOne_lt_one hF])

/-! ### Endpoints -/

/-- The identity is the disc-normalised solution for `0 · μ_F`. -/
theorem isDiscNormalizedSolution_id :
    IsDiscNormalizedSolution id (fun z => (0 : ℂ) * complexDilatation F z) := by
  refine ⟨⟨1, isKQC_one_of_conformal isOpen_ball
    ⟨differentiableOn_id, injOn_id _, image_id _⟩⟩, image_id _, ?_, id,
    isHomeoExtension_id unitDisc, rfl, rfl, rfl⟩
  exact Filter.Eventually.of_forall fun z => by
    show complexDilatation id z = 0 * complexDilatation F z
    rw [zero_mul]; exact nxT_complexDilatation_id z

/-- `F` is the disc-normalised solution for `1 · μ_F` if it fixes the unit circle. -/
theorem isDiscNormalizedSolution_self (hFb : ∀ ζ : ℂ, ‖ζ‖ = 1 → F ζ = ζ) :
    IsDiscNormalizedSolution F (fun z => (1 : ℂ) * complexDilatation F z) := by
  have hcl : closure unitDisc = closedBall (0 : ℂ) 1 := closure_ball 0 one_ne_zero
  have himg : F '' unitDisc = unitDisc := hF.2.2.2.1
  have hE := acl_isHomeoExtension_map (U := unitDisc) isBounded_ball
    (by rw [hcl]; exact hF.1) (by rw [hcl]; exact hF.2.1)
  rw [himg] at hE
  refine ⟨⟨K, hF.2.2.2.2⟩, himg, ?_, OnePoint.map F, hE, ?_, ?_, ?_⟩
  · exact Filter.Eventually.of_forall fun z => (one_mul _).symm
  · show ((F 1 : ℂ) : ExtPlane) = ((1 : ℂ) : ExtPlane)
    rw [hFb 1 (by simp)]
  · show ((F I : ℂ) : ExtPlane) = ((I : ℂ) : ExtPlane)
    rw [hFb I (by simp)]
  · show ((F (-1) : ℂ) : ExtPlane) = ((-1 : ℂ) : ExtPlane)
    rw [hFb (-1) (by simp)]

theorem norm_lt_of_le_one {t : ℂ} (ht : ‖t‖ ≤ 1) : ‖t‖ < (K + 1) / K :=
  lt_of_le_of_lt ht ((one_lt_div (by linarith [hF.one_le])).2 (by linarith))

theorem beltramiPathBar_zero {z : ℂ} (hz : ‖z‖ ≤ 1) : beltramiPathBar F 0 z = z := by
  have ht : ‖(0 : ℂ)‖ < (K + 1) / K := norm_lt_of_le_one hF (by simp)
  have hu := discNormalizedSolution_unique (kOne_nonneg hF) (kOne_lt_one hF)
    (isBeltramiCoeff_smul_dilatation hF ht) (isDiscNormalizedSolution_beltramiPath hF ht)
    (isDiscNormalizedSolution_id hF)
  refine eqOn_closedBall_of_eqOn_ball (isQCDiscHomeo_beltramiPathBar hF ht).1 continuousOn_id
    (fun w hw => ?_) (mem_closedBall_zero_iff.2 hz)
  rw [beltramiPathBar_eq hF ht (mem_ball_zero_iff.1 hw)]
  exact hu hw

theorem beltramiPathBar_one (hFb : ∀ ζ : ℂ, ‖ζ‖ = 1 → F ζ = ζ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    beltramiPathBar F 1 z = F z := by
  have ht : ‖(1 : ℂ)‖ < (K + 1) / K := norm_lt_of_le_one hF (by simp)
  have hu := discNormalizedSolution_unique (kOne_nonneg hF) (kOne_lt_one hF)
    (isBeltramiCoeff_smul_dilatation hF ht) (isDiscNormalizedSolution_beltramiPath hF ht)
    (isDiscNormalizedSolution_self hF hFb)
  refine eqOn_closedBall_of_eqOn_ball (isQCDiscHomeo_beltramiPathBar hF ht).1 hF.1
    (fun w hw => ?_) (mem_closedBall_zero_iff.2 hz)
  rw [beltramiPathBar_eq hF ht (mem_ball_zero_iff.1 hw)]
  exact hu hw

/-! ### Joint continuity on `[0,1] × closedBall 0 1` -/

theorem norm_unitInterval_lt (t : unitInterval) : ‖((t : ℝ) : ℂ)‖ < (K + 1) / K := by
  refine norm_lt_of_le_one hF ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg t.2.1]
  exact t.2.2

/-- Li–Zhong Theorem 13.8: `t ↦ ã_t w` is continuous for `w` in the open disc. -/
theorem continuous_beltramiPathBar_apply {w : ℂ} (hw : ‖w‖ < 1) :
    Continuous fun t : unitInterval => beltramiPathBar F ((t : ℝ) : ℂ) w := by
  have hK := hF.one_le
  have hc := thm13_8_ahlfors_bers_continuous (P := ball (0 : ℂ) ((K + 1) / K))
    (μ := fun t z => t * complexDilatation F z) (f := beltramiPath F) isOpen_ball
    (kOne_nonneg hF) (kOne_lt_one hF)
    (fun t ht => isBeltramiCoeff_smul_dilatation hF (mem_ball_zero_iff.1 ht))
    (fun z _ => (continuous_id.mul continuous_const).continuousOn)
    (fun t ht => isDiscNormalizedSolution_beltramiPath hF (mem_ball_zero_iff.1 ht))
    w (mem_ball_zero_iff.2 hw)
  have h2 : Continuous fun t : unitInterval => beltramiPath F ((t : ℝ) : ℂ) w :=
    hc.comp_continuous (continuous_ofReal.comp continuous_subtype_val)
      fun t => mem_ball_zero_iff.2 (norm_unitInterval_lt hF t)
  refine h2.congr fun t => ?_
  exact (beltramiPathBar_eq hF (norm_unitInterval_lt hF t) hw).symm

/-- The centres `c_t = ã_t 0`, `t ∈ [0,1]`, stay in a compact subset of the open disc. -/
theorem exists_norm_beltramiPathBar_zero_le :
    ∃ ρ < 1, ∀ t : unitInterval, ‖beltramiPathBar F ((t : ℝ) : ℂ) 0‖ ≤ ρ := by
  have hc := (continuous_beltramiPathBar_apply hF (w := 0) (by simp)).norm
  obtain ⟨x, -, hmax⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc.continuousOn
  refine ⟨_, ?_, fun t => isMaxOn_iff.1 hmax t (mem_univ t)⟩
  exact (isQCDiscHomeo_beltramiPathBar hF (norm_unitInterval_lt hF x)).norm_lt_one (by simp)

/-- **Uniform Hölder bound.** -/
theorem norm_beltramiPathBar_sub_le {t : ℂ} (ht : ‖t‖ < (K + 1) / K) {ρ : ℝ} (hρ1 : ρ < 1)
    (hρ : ‖beltramiPathBar F t 0‖ ≤ ρ) {u v : ℂ} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖beltramiPathBar F t u - beltramiPathBar F t v‖ ≤
      2 / (1 - ρ) ^ 2 * (16 * ‖u - v‖ ^ (1 / ((1 + (K - 1) / K) / (1 - (K - 1) / K)))) := by
  have ha := isQCDiscHomeo_beltramiPathBar hF ht
  set a := beltramiPathBar F t with hadef
  set c := a 0 with hcdef
  have hc : ‖c‖ < 1 := ha.norm_lt_one (by simp)
  have hb := isNormalizedQCDisc_conj ha (z := 0) (by simp)
  have hmori := norm_sub_le_mori hb (mem_closedBall_zero_iff.2 hu) (mem_closedBall_zero_iff.2 hv)
  simp only [neg_zero, diskAut_zero_left] at hmori
  have hau := ha.norm_le_one hu
  have hav := ha.norm_le_one hv
  have e1 : a u = diskAut (-c) (diskAut c (a u)) := (diskAut_neg_diskAut hc hau).symm
  have e2 : a v = diskAut (-c) (diskAut c (a v)) := (diskAut_neg_diskAut hc hav).symm
  have hnc : ‖-c‖ < 1 := by rwa [norm_neg]
  have hL := norm_diskAut_sub_le hnc (diskAut_norm_le_one c _ hc hau)
    (diskAut_norm_le_one c _ hc hav)
  rw [norm_neg] at hL
  have hcmp : 2 / (1 - ‖c‖) ^ 2 ≤ 2 / (1 - ρ) ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (pow_pos (by linarith) 2)
      (pow_le_pow_left₀ (by linarith) (by linarith) 2)
  rw [e1, e2]
  calc ‖diskAut (-c) (diskAut c (a u)) - diskAut (-c) (diskAut c (a v))‖
      ≤ 2 / (1 - ‖c‖) ^ 2 * ‖diskAut c (a u) - diskAut c (a v)‖ := hL
    _ ≤ 2 / (1 - ρ) ^ 2 * (16 * ‖u - v‖ ^ (1 / ((1 + (K - 1) / K) / (1 - (K - 1) / K)))) :=
        mul_le_mul hcmp hmori (norm_nonneg _) (by positivity)

/-- **Joint continuity of the Beltrami path** on `[0,1] × closedBall 0 1`. -/
theorem continuousOn_beltramiPathBar :
    ContinuousOn (fun p : unitInterval × ℂ => beltramiPathBar F ((p.1 : ℝ) : ℂ) p.2)
      (univ ×ˢ closedBall 0 1) := by
  obtain ⟨ρ, hρ1, hρ⟩ := exists_norm_beltramiPathBar_zero_le hF
  have hK₁ := kOne_quot_pos hF
  set K₁ := (1 + (K - 1) / K) / (1 - (K - 1) / K) with hK₁def
  have hLpos : 0 < 2 / (1 - ρ) ^ 2 := div_pos (by norm_num) (pow_pos (by linarith) 2)
  have hρne : 1 - ρ ≠ 0 := by linarith
  refine continuousOn_of_uniform_modulus (G := fun (t : unitInterval) z =>
      beltramiPathBar F ((t : ℝ) : ℂ) z) ball_subset_closedBall
    (closure_ball (0 : ℂ) one_ne_zero).ge ?_ fun w hw =>
      continuous_beltramiPathBar_apply hF (mem_ball_zero_iff.1 hw)
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := exists_delta_mori hK₁ (div_pos hε hLpos)
  refine ⟨δ, hδ, fun t u hu v hv huv => ?_⟩
  have h := norm_beltramiPathBar_sub_le hF (norm_unitInterval_lt hF t) hρ1 (hρ t)
    (mem_closedBall_zero_iff.1 hu) (mem_closedBall_zero_iff.1 hv)
  have h2 := hδε ‖u - v‖ (norm_nonneg _) (by rwa [← dist_eq_norm])
  rw [dist_eq_norm]
  calc _ ≤ _ := h
    _ < 2 / (1 - ρ) ^ 2 * (ε / (2 / (1 - ρ) ^ 2)) := mul_lt_mul_of_pos_left h2 hLpos
    _ = ε := by field_simp

end Path

end Thurston.MS
