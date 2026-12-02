module

public import Thurston.Levy.AnnularBorderedCore

@[expose] public section

/-! # Holomorphic collars on both boundaries of a round band -/

open Set Metric Function Topology LiZhongQC
open scoped Manifold ContDiff
noncomputable section
namespace Thurston
namespace ConfAnnulus

universe u

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] {A : Finset X}
  (C : ConfAnnulus (puncturedOpens A))

/-- A point in the annulus lies in the closed band precisely when
its radius lies between the two bounds. -/
theorem intoSurface_mem_closedBand_iff {r R : ℝ}
    (hr : C.r₁ < r) (hR : R < C.r₂) {z : ℂ} (hz : z ∈ C.dom) :
    C.intoSurface z ∈ C.closedBand r R ↔ r ≤ ‖z‖ ∧ ‖z‖ ≤ R := by
  constructor
  · rintro ⟨w, hw, he⟩
    exact (C.injOn_intoSurface (closedBand_radial_subset hr hR hw) hz he) ▸ hw
  · exact fun h => ⟨z, h, rfl⟩

/-- The holomorphic collar with exterior on the inner radial side. -/
def innerClosedBandCollar {r R : ℝ} (hr : C.r₁ < r) (h : r < R) (hR : R < C.r₂) :
    HolomorphicCapBoundary (K := C.closedBand r R) (C.radialLoop r ⟨hr, h.trans hR⟩) := by
  have hr0 := C.pos.trans hr
  have hB := closedBand_radial_subset hr hR
  have hInt : interior (C.closedBand r R) = C.intoSurface '' annulus r R :=
    (embedded_round_band_geometry hr0 h
      (C.continuousOn_intoSurface.mono hB) (C.injOn_intoSurface.mono hB)).2.1
  have hD : annulus C.r₁ R ⊆ C.dom := annulus_subset_annulus le_rfl hR.le
  refine ⟨r, hr0, annulus C.r₁ R, isOpen_annulus _ _, ?_, C.e, fun z hz => C.holo z (hD hz),
    C.inj.mono hD, fun _ => rfl, ?_, ?_⟩
  · intro z
    change C.r₁ < ‖(r : ℂ) * (z : ℂ)‖ ∧ ‖(r : ℂ) * (z : ℂ)‖ < R
    simpa only [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      using And.intro hr h
  · intro z hz hzr
    exact fun hzK => hzr.not_ge ((C.intoSurface_mem_closedBand_iff hr hR (hD hz)).mp hzK).1
  · intro z hz hzr
    rw [hInt]
    exact ⟨z, ⟨hzr, hz.2⟩, rfl⟩

/-- The holomorphic collar around the other boundary uses inversion,
which places the exterior on its inner radial side. -/
def outerClosedBandCollar {r R : ℝ} (hr : C.r₁ < r) (h : r < R) (hR : R < C.r₂) :
    HolomorphicCapBoundary (K := C.closedBand r R)
      (reverseLoop (C.radialLoop R ⟨hr.trans h, hR⟩)) := by
  have hR0 := C.pos.trans (hr.trans h)
  have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR0.ne'
  let v (z : ℂ) := (R : ℂ) ^ 2 / z
  have hvD {z : ℂ} (hz : z ≠ 0) : DifferentiableAt ℂ v z := by
    have hConst : DifferentiableAt ℂ (fun _ : ℂ => (R : ℂ)^2) z := by fun_prop
    exact hConst.div differentiableAt_id hz
  let O := {z : ℂ | z ≠ 0} ∩ v ⁻¹' annulus r C.r₂
  have hvC : ContinuousOn v ({0}ᶜ : Set ℂ) :=
    fun _ hz => (hvD hz).continuousAt.continuousWithinAt
  have hO : IsOpen O := hvC.isOpen_inter_preimage isOpen_compl_singleton (isOpen_annulus _ _)
  have hD {z : ℂ} (hz : z ∈ O) : v z ∈ C.dom :=
    ⟨hr.trans hz.2.1, hz.2.2⟩
  have hInvol {z : ℂ} (hz : z ≠ 0) : v (v z) = z := by
    dsimp [v]
    field_simp [hRne, hz]
  have hRv (z : Circle) : v ((R : ℂ) * (z : ℂ)) = (R : ℂ) * ((z⁻¹ : Circle) : ℂ) := by
    have hz : (z : ℂ) ≠ 0 := Circle.coe_ne_zero z
    simp only [v, Circle.coe_inv]
    field_simp [hRne, hz]
  have hNorm (z : ℂ) : ‖v z‖ = R ^ 2 / ‖z‖ := by
    rw [show v z = (R : ℂ) ^ 2 / z from rfl, norm_div, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hR0.le]
  have hB := closedBand_radial_subset hr hR
  have hInt : interior (C.closedBand r R) = C.intoSurface '' annulus r R :=
    (embedded_round_band_geometry (C.pos.trans hr) h
      (C.continuousOn_intoSurface.mono hB) (C.injOn_intoSurface.mono hB)).2.1
  refine ⟨R, hR0, O, hO, ?_, C.e ∘ v, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    refine ⟨mul_ne_zero hRne (Circle.coe_ne_zero z), ?_⟩
    change r < ‖v ((R : ℂ) * (z : ℂ))‖ ∧ ‖v ((R : ℂ) * (z : ℂ))‖ < C.r₂
    rw [hRv, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hR0.le]
    exact ⟨h, hR⟩
  · intro z hz
    exact (C.holo _ (hD hz)).comp z (hvD hz.1).mdifferentiableAt
  · intro z hz w hw he
    have hv := C.inj (hD hz) (hD hw) he
    rw [← hInvol hz.1, ← hInvol hw.1, hv]
  · intro z
    change C.e ((R : ℂ) * ((z⁻¹ : Circle) : ℂ)) = C.e (v ((R : ℂ) * (z : ℂ)))
    rw [hRv]
  · intro z hz hzR
    change C.intoSurface (v z) ∉ C.closedBand r R
    have hlt : R < ‖v z‖ := by
      rw [hNorm]
      exact (lt_div_iff₀ (norm_pos_iff.mpr hz.1)).mpr (by nlinarith [mul_lt_mul_of_pos_left hzR hR0])
    exact fun hk => hlt.not_ge ((C.intoSurface_mem_closedBand_iff hr hR (hD hz)).mp hk).2
  · intro z hz hzR
    change C.intoSurface (v z) ∈ interior (C.closedBand r R)
    rw [hInt]
    have hlt : ‖v z‖ < R := by
      rw [hNorm]
      exact (div_lt_iff₀ (norm_pos_iff.mpr hz.1)).mpr (by nlinarith [mul_lt_mul_of_pos_left hzR hR0])
    exact ⟨v z, ⟨hz.2.1, hlt⟩, rfl⟩

/-- The two collars of the conformal band. -/
def closedBandHolomorphicBoundary {r R : ℝ} (hr : C.r₁ < r) (h : r < R) (hR : R < C.r₂)
    (i : ULift.{u} Bool) :
    HolomorphicCapBoundary (K := C.closedBand r R) (C.closedBandCore hr h hR |>.boundary i) := by
  rcases i with ⟨b⟩
  cases b
  · exact C.innerClosedBandCollar hr h hR
  · exact C.outerClosedBandCollar hr h hR

/-- On either boundary the collar retains that radial coordinate in
the original conformal annulus, possibly with reversed parameter. -/
theorem closedBandHolomorphicBoundary_radial_chart {r R : ℝ}
    (hr : C.r₁ < r) (h : r < R) (hR : R < C.r₂) (i : ULift.{u} Bool)
    {z : ℂ} (hz : z ∈ sphere (0 : ℂ) (C.closedBandHolomorphicBoundary hr h hR i).radius) :
    ∃ w ∈ C.dom, ‖w‖ = (C.closedBandHolomorphicBoundary hr h hR i).radius ∧
      C.e w = (C.closedBandHolomorphicBoundary hr h hR i).chart z := by
  rcases i with ⟨b⟩
  cases b
  · change z ∈ sphere (0 : ℂ) r at hz
    have hz' := mem_sphere_zero_iff_norm.mp hz
    exact ⟨z, ⟨hz'.symm ▸ hr, hz'.symm ▸ h.trans hR⟩, hz', rfl⟩
  · change z ∈ sphere (0 : ℂ) R at hz
    have hz' := mem_sphere_zero_iff_norm.mp hz
    have hR0 := C.pos.trans (hr.trans h)
    let w := (R : ℂ) ^ 2 / z
    have hw : ‖w‖ = R := by
      change ‖(R : ℂ) ^ 2 / z‖ = R
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR0.le, hz']
      field_simp
    exact ⟨w, ⟨hw.symm ▸ hr.trans h, hw.symm ▸ hR⟩, hw, rfl⟩

end ConfAnnulus
end Thurston

