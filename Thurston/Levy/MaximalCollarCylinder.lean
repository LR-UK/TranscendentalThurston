module

public import Thurston.Cylinder.ChooseOriginalCylinders
public import Thurston.Cylinder.NaturalStrip
public import Thurston.Modulus.AnnulusImage

@[expose] public section

/-! # A flat subcylinder extends to a maximal cylinder of at least its modulus -/

open Set Filter Topology LiZhongQC
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

/-- A given flat cylinder on a finite-area surface lies wholly in a
maximal cylinder in the same direction. The extension preserves its
circumference and can only increase its conformal modulus. -/
theorem FlatCylChart.exists_maximal_containing_of_finite_area
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q) (B : FlatCylChart q)
    {x : ℕ → X} {P : ℕ → Set X} (hP : IsChartPartition X x P)
    (hfin : densityArea (flatDensity q univ) ≠ ⊤) :
    ∃ D : FlatCylChart q, B.annulus.image ⊆ D.annulus.image ∧
      B.ℓ = D.ℓ ∧ B.annulus.mod ≤ D.annulus.mod ∧
      D.IsMaximal := by
  let z : ℂ := (B.w / 2 : ℝ) * Complex.I
  have hz : z ∈ flatStrip B.w := by
    change 0 < z.im ∧ z.im < B.w
    simp only [z, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero]
    constructor <;> linarith [B.hw]
  obtain ⟨γ, hγeq, hγ⟩ :=
    isTraj_naturalStrip_line (fun z hz => B.natural_neg_at hz) hz
  have hγ₀ : γ 0 ∈ B.F '' flatStrip B.w := by
    refine ⟨z, hz, ?_⟩
    simp only [hγeq, Complex.ofReal_zero, add_zero]
  obtain ⟨C, hC⟩ := B.exists_centered_on_trajectory hq hγ hγ₀
  obtain ⟨E, hCE, hmax⟩ := C.exists_maximal_extension_of_finite_area hq B.hℓ hP hfin
  let D := E.toFlatCylChart hq B.hℓ
  have hqv : IsHolQuadDiff (-q) := Submodule.neg_mem _ hq
  have hD : D.annulus.image = E.image :=
    D.image_annulus.trans (E.toFlatCylChart_image_eq hq B.hℓ)
  have hC' : (C.toFlatCylChart hq B.hℓ).annulus.image = B.annulus.image :=
    ((C.toFlatCylChart hq B.hℓ).image_annulus.trans (C.toFlatCylChart_image_eq hq B.hℓ)).trans
      (hC.trans B.image_annulus.symm)
  have hwidth : C.leftWidth + C.rightWidth ≤ E.leftWidth + E.rightWidth := by
    have hcl := closure_mono hCE
    have hc : -C.leftWidth < C.rightWidth := by linarith [C.left_pos, C.right_pos]
    have he : -E.leftWidth < E.rightWidth := by linarith [E.left_pos, E.right_pos]
    simp only [CenteredCylinder.interval, closure_Ioo hc.ne, closure_Ioo he.ne] at hcl
    have hl := (hcl (show -C.leftWidth ∈ Icc (-C.leftWidth) C.rightWidth by
      exact ⟨le_rfl, by linarith [C.left_pos, C.right_pos]⟩)).1
    have hr := (hcl (show C.rightWidth ∈ Icc (-C.leftWidth) C.rightWidth by
      exact ⟨by linarith [C.left_pos, C.right_pos], le_rfl⟩)).2
    linarith
  refine ⟨D, ?_, rfl, ?_, ?_⟩
  · rw [B.image_annulus, ← hC, hD]
    exact CenteredCylinder.image_subset_of_interval_subset hqv hCE
  · rw [← ConfAnnulus.mod_eq_of_image_eq hC', FlatCylChart.mod_annulus, D.mod_annulus]
    apply ENNReal.ofReal_le_ofReal
    exact div_le_div_of_nonneg_right hwidth B.hℓ.le
  · intro D' hsub
    rw [← D.image_annulus, hD] at hsub
    have h₀ : γ 0 ∈ E.image := by
      refine ⟨(0 : ℂ), ?_, by simpa using E.central 0⟩
      change (0 : ℂ).im ∈ E.interval
      rw [Complex.zero_im]
      exact ⟨neg_lt_zero.mpr E.left_pos, E.right_pos⟩
    obtain ⟨E', hE'⟩ := D'.exists_centered_on_trajectory hq hγ (hsub h₀)
    have heq := E.period_eq E' B.hℓ D'.hℓ
    let K : CenteredCylinder (-q) γ B.ℓ :=
      ⟨E'.leftWidth, E'.rightWidth, E'.left_pos, E'.right_pos, E'.F, E'.natural,
        E'.central, by rw [heq]; exact E'.periodic, by rw [heq]; exact E'.injective_mod_period⟩
    have hK : K.image = D'.F '' flatStrip D'.w := hE'
    rw [← hK] at hsub
    rw [← hK, ← D.image_annulus, hD]
    exact CenteredCylinder.image_subset_of_interval_subset hqv (hmax K (E.interval_subset_of_image_subset hqv K hsub))

/-- Rotation of the differential preserves its flat density. -/
theorem flatDensity_smul_of_norm_one {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (q : X → ℂ → ℂ) (W : Set X) {v : ℂ} (hv : ‖v‖ = 1) :
    flatDensity (v • q) W = flatDensity q W := by
  funext x z
  simp only [flatDensity]
  congr 1
  funext w
  change ENNReal.ofReal (Real.sqrt ‖v * q x w‖) = _
  rw [norm_mul, hv, one_mul]

/-- The open subset swept out by maximal flat cylinders of modulus
larger than the threshold, with no restriction on the direction. -/
def longMaximalFlatCylinderRegion {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] (q : X → ℂ → ℂ) (K : ℝ≥0∞) : Set X :=
  {x | ∃ v : ℂ, ‖v‖ = 1 ∧ ∃ D : FlatCylChart (v • q),
    D.IsMaximal ∧ K < D.annulus.mod ∧ x ∈ D.annulus.image}

theorem isOpen_longMaximalFlatCylinderRegion {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] (q : X → ℂ → ℂ) (K : ℝ≥0∞) : IsOpen (longMaximalFlatCylinderRegion q K) := by
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  obtain ⟨v, hv, D, hD, hmod, hx⟩ := hx
  have he : IsOpen (D.annulus.image : Set X) :=
    (isOpen_annulus _ _).image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ)
      D.annulus.continuousOn_e D.annulus.inj rfl
  exact mem_of_superset (he.mem_nhds hx) fun y hy => ⟨v, hv, D, hD, hmod, hy⟩

/-- The union of the long maximal cylinders contains the image of every
long flat subcylinder, including the annuli constructed in the collars. -/
theorem FlatCylChart.image_subset_longMaximalFlatCylinderRegion
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q) {v : ℂ} (hv : ‖v‖ = 1)
    (B : FlatCylChart (v • q)) {K : ℝ≥0∞} (hK : K < B.annulus.mod)
    {x : ℕ → X} {P : ℕ → Set X} (hP : IsChartPartition X x P)
    (hfin : densityArea (flatDensity q univ) ≠ ⊤) :
    B.annulus.image ⊆ longMaximalFlatCylinderRegion q K := by
  have hvq : IsHolQuadDiff (v • q) := (holQuadDiffSubmodule _).smul_mem v hq
  have hvfin : densityArea (flatDensity (v • q) univ) ≠ ⊤ := by
    rwa [flatDensity_smul_of_norm_one q univ hv]
  obtain ⟨D, hsub, -, hmod, hD⟩ := B.exists_maximal_containing_of_finite_area hvq hP hvfin
  exact fun y hy => ⟨v, hv, D, hD, hK.trans_le hmod, hsub hy⟩

end Thurston
