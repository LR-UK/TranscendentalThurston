module

public import Thurston.Topology.OnePointIsotopy
public import LiZhongQC.Ch05.S21_UniversalTeichmuller

@[expose] public section

/-! # The Beltrami path of a normalised sphere homeomorphism -/

open Set Filter Metric Topology Complex MeasureTheory LiZhongQC TauCeti unitInterval

noncomputable section
namespace Thurston

/-- Pointwise parameter continuity of a uniformly quasiconformal
normalised family implies joint continuity on the affine plane. -/
theorem continuous_eval_of_normalizedQC_family
    (F : I → ℂ → ℂ) {K : ℝ} (hF : ∀ t, IsKQCNormalizedPlane (F t) K)
    (hcont : ∀ z, Continuous fun t => F t z) :
    Continuous (fun x : I × ℂ => F x.1 x.2) := by
  apply continuous_iff_continuousAt.2
  rintro ⟨t₀, z₀⟩
  rw [ContinuousAt, Filter.tendsto_iff_seq_tendsto]
  intro u hu
  have ht : Tendsto (fun n => (u n).1) atTop (𝓝 t₀) :=
    (continuous_fst.tendsto (t₀, z₀)).comp hu
  have hz : Tendsto (fun n => (u n).2) atTop (𝓝 z₀) :=
    (continuous_snd.tendsto (t₀, z₀)).comp hu
  have hp : Tendsto (fun n => F (u n).1 z₀) atTop (𝓝 (F t₀ z₀)) :=
    ((hcont z₀).tendsto t₀).comp ht
  refine Metric.tendsto_nhds.2 (fun ε hε => ?_)
  let D := ball z₀ 1
  have hqc (n : ℕ) : IsKQC (F (u n).1) D K :=
    ac_t_isKQC_restrict (hF _).1 isOpen_ball (subset_univ _)
  let M := lambdaInv (K * quadLambda (‖z₀‖ + 1))
  have hM (n : ℕ) (z : ℂ) (hz : z ∈ D) : ‖F (u n).1 z‖ ≤ M := by
    refine t203_lim_nb_upper (hF _) (by positivity) ?_
    have h := norm_sub_norm_le z z₀
    rw [mem_ball, dist_eq_norm] at hz
    linarith
  obtain ⟨θ, hθ, hEq⟩ := nf_f_equicontinuous_of_isKQC hqc hM
    (mem_ball_self (by norm_num : (0 : ℝ) < 1)) (half_pos hε)
  filter_upwards [Metric.tendsto_nhds.1 hz _ (lt_min hθ zero_lt_one),
    Metric.tendsto_nhds.1 hp _ (half_pos hε)] with n hn ht₀
  have hzn : (u n).2 ∈ D := mem_ball.2 (hn.trans_le (min_le_right _ _))
  have hε₁ := hEq n _ hzn (hn.trans_le (min_le_left _ _))
  have htri := dist_triangle (F (u n).1 (u n).2) (F (u n).1 z₀) (F t₀ z₀)
  change dist (F (u n).1 (u n).2) (F t₀ z₀) < ε
  linarith

/-- For uniformly bounded dilatation, a continuous normalised family
starting at the identity extends to a sphere isotopy fixing infinity. -/
theorem exists_ambientIsotopy_of_normalizedQC_family
    (F : I → ℂ → ℂ) {K : ℝ} (hF : ∀ t, IsKQCNormalizedPlane (F t) K)
    (hcont : ∀ z, Continuous fun t => F t z) (hzero : ∀ z, F 0 z = z) :
    ∃ Ψ : AmbientIsotopy (OnePoint ℂ),
      (∀ t : I, Ψ.toContinuousMap (t, OnePoint.infty) = OnePoint.infty) ∧
      ∀ t : I, ∀ z : ℂ, Ψ.toContinuousMap (t, (z : OnePoint ℂ)) = (F t z : OnePoint ℂ) := by
  let Φ : C(I × ℂ, ℂ) := ⟨fun x => F x.1 x.2, continuous_eval_of_normalizedQC_family F hF hcont⟩
  refine exists_ambientIsotopy_onePoint_of_uniformly_proper Φ hzero (fun t => ?_) ?_
  · refine ⟨fun x y h => (hF t).1.2.2.1.2.1 (mem_univ x) (mem_univ y) h, ?_⟩
    intro z
    have hz : z ∈ F t '' univ := by rw [(hF t).2.1]; exact mem_univ z
    obtain ⟨w, -, hw⟩ := hz
    exact ⟨w, hw⟩
  · intro C hC
    obtain ⟨M, hM⟩ := hC.isBounded.exists_norm_le
    let R := max 1 M
    have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
    refine ⟨closedBall (0 : ℂ) (lambdaInv (K * quadLambda R)), isCompact_closedBall _ _, ?_⟩
    intro t z hz
    exact mem_closedBall_zero_iff.2 (t203_lim_nb_lower (hF t) hR
      ((hM _ hz).trans (le_max_right _ _)))

/-- A normalised quasiconformal plane homeomorphism is isotopic to the
identity on the sphere relative to zero, one and infinity. -/
theorem isIsotopicToIdRel_onePointCongr_of_normalizedQC
    (f : ℂ ≃ₜ ℂ) {K : ℝ} (hf : IsKQCNormalizedPlane f K) :
    IsotopicToIdRel ({OnePoint.infty, ((0 : ℂ) : OnePoint ℂ),
      ((1 : ℂ) : OnePoint ℂ)} : Set (OnePoint ℂ)) f.onePointCongr := by
  let k := (K - 1) / (K + 1)
  have hK : 1 ≤ K := hf.1.2.1
  have hk₀ : 0 ≤ k := div_nonneg (by linarith) (by linarith)
  have hk : k < 1 := (div_lt_one (by linarith : 0 < K + 1)).2 (by linarith)
  let R := 2 / (1 + k)
  have hden : 0 < 1 + k := by linarith
  have hR : 1 < R := (lt_div_iff₀ hden).2 (by linarith)
  let k' := R * k
  have hk'₀ : 0 ≤ k' := mul_nonneg (zero_lt_one.trans hR).le hk₀
  have hk' : k' < 1 := by
    change (2 / (1 + k)) * k < 1
    rw [div_mul_eq_mul_div₀, div_lt_one hden]
    linarith
  let P := ball (0 : ℂ) R
  let μ (t z : ℂ) := t * complexDilatation f z
  have hμ₀ : IsBeltramiCoeff (complexDilatation f) univ k :=
    (thm10_2_genHomeoSolution_of_isKQC hf.1).1
  have hμ (t : ℂ) (ht : t ∈ P) : IsBeltramiCoeff (μ t) univ k' := by
    refine ⟨aestronglyMeasurable_const.mul hμ₀.1, ?_⟩
    filter_upwards [hμ₀.2] with z hz
    change ‖t * complexDilatation f z‖ ≤ k'
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left hz (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (mem_ball_zero_iff.1 ht).le hk₀)
  let G (t : ℂ) := normalizedSolution (μ t)
  have hG (t : ℂ) (ht : t ∈ P) : IsNormalizedSolution (G t) (μ t) ∧
      IsKQC (G t) univ ((1 + k') / (1 - k')) := by
    obtain ⟨g, hg, hq, hu⟩ := thm13_7_normalized_existence hk'₀ hk' (hμ t ht)
    have he : ∃ g, IsNormalizedSolution g (μ t) := ⟨g, hg⟩
    have hs : IsNormalizedSolution (G t) (μ t) := by
      dsimp [G]
      rw [normalizedSolution, dite_eq_left he]
      exact he.choose_spec
    exact ⟨hs, hu _ hs ▸ hq⟩
  have hμdiff (z : ℂ) : DifferentiableOn ℂ (fun t => μ t z) P :=
    (differentiable_id.mul (differentiable_const _)).differentiableOn
  have hGdiff := thm13_8_ahlfors_bers_holomorphic (P := P) isOpen_ball hk'₀ hk' hμ hμdiff
    (f := G) (fun t ht => (hG t ht).1)
  let F (t : I) := G ((t : ℝ) : ℂ)
  have htP (t : I) : ((t : ℝ) : ℂ) ∈ P := by
    apply mem_ball_zero_iff.2
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg t.2.1]
    exact t.2.2.trans_lt hR
  have hF (t : I) : IsKQCNormalizedPlane (F t) ((1 + k') / (1 - k')) := by
    obtain ⟨hsol, hqc⟩ := hG _ (htP t)
    exact ⟨hqc, hsol.2.1, hsol.2.2.1, hsol.2.2.2.1⟩
  have hcont (z : ℂ) : Continuous fun t => F t z :=
    (hGdiff z).continuousOn.comp_continuous (Complex.continuous_ofReal.comp continuous_subtype_val) htP
  have hzero (z : ℂ) : F 0 z = z := by
    change normalizedSolution (μ 0) z = z
    have hm : μ 0 = 0 := funext (fun w => zero_mul _)
    rw [hm, bB_l_normalizedSolution_zero]
    rfl
  have hone (z : ℂ) : F 1 z = f z := by
    have hm : μ 1 = complexDilatation f := funext (fun w => one_mul _)
    have hfsol : IsNormalizedSolution f (μ 1) := by
      rw [hm]
      exact ⟨⟨K, hf.1⟩, hf.2.1, hf.2.2.1, hf.2.2.2, Eventually.of_forall fun _ => rfl⟩
    have hs := (hG _ (htP 1)).1
    obtain ⟨g, _, _, hu⟩ := thm13_7_normalized_existence hk'₀ hk' (hμ _ (htP 1))
    exact congrFun ((hu _ hs).trans (hu _ hfsol).symm) z
  obtain ⟨Ψ, hinfty, hcoe⟩ := exists_ambientIsotopy_of_normalizedQC_family F hF hcont hzero
  refine ⟨Ψ, ?_, ?_⟩
  · intro t a ha
    rcases mem_insert_iff.1 ha with rfl | ha
    · exact hinfty t
    rcases mem_insert_iff.1 ha with rfl | ha
    · rw [hcoe, (hF t).2.2.1]
    obtain rfl := mem_singleton_iff.1 ha
    rw [hcoe, (hF t).2.2.2]
  · intro a
    induction a using OnePoint.rec with
    | infty => rw [Ψ.final_apply, hinfty]; rfl
    | coe z => rw [Ψ.final_apply, hcoe, hone]; rfl

end Thurston

