module

public import Thurston.Levy.TiltedCylinderReturn
public import Thurston.Modulus.AnnulusImage

@[expose] public section

/-! # Following one actual maximal flat cylinder along the entire ray -/

open Set Topology Complex LiZhongQC
open scoped Manifold ContDiff ENNReal NNReal
noncomputable section

namespace Thurston

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X] [Nonempty X]
  [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  {Y : ℝ≥0 → Type*} [∀ t, TopologicalSpace (Y t)] [∀ t, T2Space (Y t)]
  [∀ t, ConnectedSpace (Y t)] [∀ t, Nonempty (Y t)]
  [∀ t, ChartedSpace ℂ (Y t)] [∀ t, IsManifold 𝓘(ℂ) ω (Y t)]

/-- The same region in the original marking has a maximal cylinder at
every ray time. Its modulus has the scalar tilted formula, whose
expanding period component is nonzero in the cylinder-free case. -/
theorem exists_ray_cylinder_trajectory
    {q : X → ℂ → ℂ} (hNo : IsEmpty (FlatCylChart q))
    (T : ∀ t, X ≃ₜ Y t) (r : ∀ t, Y t → ℂ → ℂ) (k : ℝ≥0 → ℝ)
    (hT : ∀ t, IsTeichmullerMap (T t) q (r t) (k t))
    (hK : ∀ t, (1 + k t) / (1 - k t) = Real.exp (2 * (t : ℝ)))
    (b : ℝ≥0 → ℂ) (hb : ∀ t, b t ≠ 0) {t : ℝ≥0} {v : ℂ} (hv : ‖v‖ = 1)
    (E : FlatCylChart (v • (b t • r t))) (hE : E.IsMaximal) :
    ∃ A a d : ℝ, 0 < A ∧ a ≠ 0 ∧ E.annulus.mod = ENNReal.ofReal (tiltedMod A a d t) ∧
      ∀ u : ℝ≥0, ∃ (w : ℂ) (_ : ‖w‖ = 1) (F : FlatCylChart (w • (b u • r u))),
        F.IsMaximal ∧ (T u).symm '' F.annulus.image = (T t).symm '' E.annulus.image ∧
        F.annulus.mod = ENNReal.ofReal (tiltedMod A a d u) := by
  have hnv : v ≠ 0 := by intro hv₀; simp [hv₀] at hv
  obtain ⟨w, hw, D, hD, hDimg⟩ := FlatCylChart.exists_maximal_rotation_teichStretch_preimage
    (hT t) (hK t) hnv (hb t) E hE
  have hn : w ≠ 0 := by intro hw₀; simp [hw₀] at hw
  obtain ⟨c, hc⟩ := exists_flatCylinder_multiplier hn
  have hc₀ : c ≠ 0 := by intro h; simp [h] at hc
  have hcRe := FlatCylChart.real_multiplier_ne_zero_of_no_vertical hNo hw hc D
  let A := Complex.normSq c * (D.w * D.ℓ)
  let a := D.ℓ * c.re
  let d := D.ℓ * c.im
  have hA : 0 < A := mul_pos (Complex.normSq_pos.2 hc₀) (mul_pos D.hw D.hℓ)
  have ha : a ≠ 0 := mul_ne_zero D.hℓ.ne' hcRe
  have hAt (u : ℝ≥0) : ∃ (w' : ℂ) (_ : ‖w'‖ = 1) (F : FlatCylChart (w' • (b u • r u))),
        F.IsMaximal ∧ (T u).symm '' F.annulus.image = (T t).symm '' E.annulus.image ∧
        F.annulus.mod = ENNReal.ofReal (tiltedMod A a d u) := by
    obtain ⟨w', hw', F, hF, himg, hmod⟩ :=
      FlatCylChart.exists_maximal_rotation_teichStretch_image (hT u) (hK u) hc D hD (hb u)
    refine ⟨w', hw', F, hF, ?_, hmod⟩
    simp only [himg, image_image, (T u).symm_apply_apply, image_id']
    exact hDimg
  obtain ⟨_, _, F, _, hF, hFmod⟩ := hAt t
  have he : F.annulus.image = E.annulus.image := by
    exact (Set.image_injective.mpr (T t).symm.injective) hF
  exact ⟨A, a, d, hA, ha, (ConfAnnulus.mod_eq_of_image_eq he.symm).trans hFmod, hAt⟩

end Thurston
