module

public import LiZhongQC.Ch03.S15_Distortion
public import Thurston.Modulus.CurveModulus

@[expose] public section

/-! # Stretching a round annulus by a power of its radius -/

open Set Function Metric LiZhongQC
open scoped ENNReal
noncomputable section
namespace Thurston

/-- The inverse of the usual radial distortion example on the unit disc. -/
def radialAnnulusStretch (K : ℝ) (z : ℂ) : ℂ :=
  ((‖z‖ ^ (K - 1) : ℝ) : ℂ) * z

theorem norm_radialAnnulusStretch {K : ℝ} (hK : 1 ≤ K) (z : ℂ) :
    ‖radialAnnulusStretch K z‖ = ‖z‖ ^ K := by
  rcases eq_or_ne z 0 with rfl | hz
  · have hK₀ : K ≠ 0 := by linarith
    simp [radialAnnulusStretch, Real.zero_rpow hK₀]
  · have hp := norm_pos_iff.mpr hz
    unfold radialAnnulusStretch
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hp.le _)]
    calc
      _ = ‖z‖ ^ (K - 1) * ‖z‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = ‖z‖ ^ K := by rw [← Real.rpow_add hp, sub_add_cancel]

/-- The radial annulus stretch preserves angle and raises both radii
to the power (K). -/
theorem radialAnnulusStretch_image {K r R : ℝ} (hK : 1 ≤ K) (hr : 0 ≤ r) (hR : 0 ≤ R) :
    radialAnnulusStretch K '' annulus r R = annulus (r ^ K) (R ^ K) := by
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hrz : r < ‖z‖ := hz.1
    have hzR : ‖z‖ < R := hz.2
    change r ^ K < ‖radialAnnulusStretch K z‖ ∧
      ‖radialAnnulusStretch K z‖ < R ^ K
    rw [norm_radialAnnulusStretch hK]
    exact ⟨Real.rpow_lt_rpow hr hrz hK₀, Real.rpow_lt_rpow (norm_nonneg z) hzR hK₀⟩
  · intro hw
    let z := w * (‖w‖ : ℂ) ^ ((1 / K : ℂ) - 1)
    have hz : radialAnnulusStretch K z = w := s15_rh_left_inv hK w
    have hNorm : ‖z‖ ^ K = ‖w‖ := by rw [← norm_radialAnnulusStretch hK z, hz]
    refine ⟨z, ⟨?_, ?_⟩, hz⟩
    · by_contra! hn
      exact hw.1.not_ge (hNorm ▸ Real.rpow_le_rpow (norm_nonneg z) hn hK₀.le)
    · by_contra! hn
      exact hw.2.not_ge (by
        rw [← hNorm]
        exact Real.rpow_le_rpow hR hn hK₀.le)
/-- The inverse radial distortion is uniformly quasiconformal on the
unit disc. This lets disjoint annular pinching regions use one
dilatation bound. -/
theorem radialAnnulusStretch_isKQC {K : ℝ} (hK : 1 ≤ K) :
    IsKQC (radialAnnulusStretch K) unitDisc K := by
  let F (z : ℂ) := z * (‖z‖ : ℂ) ^ ((1 / K : ℂ) - 1)
  obtain ⟨hF, hImg, -⟩ := radial_stretch_isKQC hK
  have hI := thm7_2_inv hF
  rw [hImg] at hI
  refine ad_isKQC_congr hI fun w hw => ?_
  have hw' : w ∈ F '' unitDisc := hImg.symm ▸ hw
  obtain ⟨z, hz, hzw⟩ := hw'
  have hJ : InjOn F unitDisc := hF.2.2.1.2.1
  change radialAnnulusStretch K w = Function.invFunOn F unitDisc w
  rw [← hzw, hJ.leftInvOn_invFunOn hz]
  exact s15_rh_left_inv hK z

/-- The modulus of the stretched round annulus is (K) times
the original modulus. -/
theorem confMod_stretched_round_annulus {r R K : ℝ} (hr : 0 < r) (hrR : r < R) (hK : 1 ≤ K) :
    confMod (annulus (r ^ K) (R ^ K)) =
      ENNReal.ofReal K * confMod (annulus r R) := by
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hR := hr.trans hrR
  rw [confMod_annulus (Real.rpow_pos_of_pos hr _) (Real.rpow_lt_rpow hr.le hrR hK₀),
    confMod_annulus hr hrR, ← ENNReal.ofReal_mul hK₀.le]
  congr 1
  rw [Real.log_div ((Real.rpow_pos_of_pos hR K).ne') ((Real.rpow_pos_of_pos hr K).ne'), Real.log_div hR.ne' hr.ne',
    Real.log_rpow hR, Real.log_rpow hr]
  ring

/-- The inverse power stretch on the annular coordinate. -/
def radialAnnulusUnstretch (K : ℝ) (z : ℂ) : ℂ :=
  z * (‖z‖ : ℂ) ^ ((1 / K : ℂ) - 1)

theorem radialAnnulusStretch_leftInverse {K : ℝ} (hK : 1 ≤ K) :
    LeftInverse (radialAnnulusStretch K) (radialAnnulusUnstretch K) :=
  s15_rh_left_inv hK

theorem radialAnnulusStretch_rightInverse {K : ℝ} (hK : 1 ≤ K) :
    RightInverse (radialAnnulusStretch K) (radialAnnulusUnstretch K) :=
  s15_rh_right_inv hK

theorem continuousOn_radialAnnulusUnstretch {K : ℝ} (hK : 1 ≤ K) :
    ContinuousOn (radialAnnulusUnstretch K) unitDisc :=
  (radial_stretch_isKQC hK).1.2.2.1.1

theorem radialAnnulusUnstretch_mem_annulus {K r R : ℝ} (hK : 1 ≤ K)
    (hr : 0 ≤ r) (hR : 0 ≤ R) {w : ℂ} (hw : w ∈ annulus (r ^ K) (R ^ K)) :
    radialAnnulusUnstretch K w ∈ annulus r R := by
  rw [← radialAnnulusStretch_image hK hr hR] at hw
  obtain ⟨z, hz, rfl⟩ := hw
  rw [radialAnnulusStretch_rightInverse hK z]
  exact hz

theorem radialAnnulusStretch_mul_circle {K ρ : ℝ} (hρ : 0 < ρ) (t : Circle) :
    radialAnnulusStretch K ((ρ : ℂ) * (t : ℂ)) = ((ρ ^ K : ℝ) : ℂ) * (t : ℂ) := by
  have hMul : ρ ^ (K - 1) * ρ = ρ ^ K := by
    calc
      _ = ρ ^ (K - 1) * ρ ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hρ, sub_add_cancel]
  unfold radialAnnulusStretch
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ.le,
    ← mul_assoc, ← Complex.ofReal_mul, hMul]

end Thurston