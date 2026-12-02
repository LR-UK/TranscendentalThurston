module

public import TauCeti.Analysis.InnerProductSpace.TwoDim

@[expose] public section

/-! # The complex orientation of the outward frame of a round hole -/

open Set Topology
open scoped ComplexConjugate

noncomputable section

namespace Thurston

attribute [local instance] Complex.finrank_real_complex_fact

/-- The outward normal of a round hole points toward its centre. With
the counterclockwise tangent this gives a negatively oriented frame. -/
theorem exists_negative_radial_counterclockwise_basis
    {z : ℂ} (hz : z ≠ 0) {k : ℝ} (hk : 0 < k) :
    ∃ b : Module.Basis (Fin 2) ℝ ℂ,
      b 0 = -z ∧ b 1 = k • (z * Complex.I) ∧ b.orientation = -Complex.orientation := by
  let v : Fin 2 → ℂ := ![-z, k • (z * Complex.I)]
  have hv : Complex.orientation.volumeForm v = -(k * Complex.normSq z) := by
    rw [← Orientation.volumeFormL_apply, Complex.orientation_volumeFormL_apply]
    simp [v, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
    ring
  have hNeg : Complex.orientation.volumeForm v < 0 := by
    rw [hv]
    exact neg_neg_of_pos (mul_pos hk (Complex.normSq_pos.2 hz))
  have hLI : LinearIndependent ℝ v := Orientation.volumeForm_apply_ne_zero_iff.1 hNeg.ne
  have hCard : Fintype.card (Fin 2) = Module.finrank ℝ ℂ := by simp [Complex.finrank_real_complex]
  let b := basisOfLinearIndependentOfCardEqFinrank hLI hCard
  have hb : ⇑b = v := coe_basisOfLinearIndependentOfCardEqFinrank hLI hCard
  have hNe : b.orientation ≠ Complex.orientation := by
    intro he
    have h := Orientation.volumeForm_apply_pos_iff.2 he
    rw [hb] at h
    exact hNeg.not_gt h
  refine ⟨b, ?_, ?_, ?_⟩
  · exact congrFun hb 0
  · exact congrFun hb 1
  · rw [(b.orientation_ne_iff_eq_neg Complex.orientation).1 hNe.symm]
    exact (neg_neg b.orientation).symm

end Thurston
