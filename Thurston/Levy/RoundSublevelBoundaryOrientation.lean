module

public import Thurston.Levy.RoundComplexCalculus
public import Thurston.Levy.NegativeRoundBoundaryFrame
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Orientation
public import TauCeti.Geometry.Manifold.Orientation.AddCircle

@[expose] public section

/-! # The orientation of a removed disc in a complex surface -/

open Set Function Filter Metric Topology TauCeti
open scoped Manifold ContDiff TauCeti.ComplexManifold

noncomputable section

namespace Thurston

local instance : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
local notation "Ibd" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
local notation "IC" => 𝓘(ℝ, ℂ)

/-- The complex orientation, with its index written as `Fin 2`. -/
def complexSurfaceOrientation (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] : Manifold.Orientation IC X (Fin 2) :=
  (complexManifoldOrientation ℂ X).reindex (finCongr (by simp))

/-- Forget complex analyticity while retaining the same real smooth
partial diffeomorphism. -/
def realRoundCoordinate {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (D : PartialDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ℂ X ω) :
    PartialDiffeomorph IC IC ℂ X ∞ :=
  { toPartialEquiv := D.toPartialEquiv
    open_source := D.open_source
    open_target := D.open_target
    contMDiffOn_toFun := by
      have h := D.contMDiffOn_toFun.of_le (show (∞ : ℕ∞ω) ≤ ω from le_top)
      simpa using h.restrictScalars ℝ
    contMDiffOn_invFun := by
      have h := D.contMDiffOn_invFun.of_le (show (∞ : ℕ∞ω) ≤ ω from le_top)
      simpa using h.restrictScalars ℝ }

/-- A counterclockwise circle in a holomorphic chart is negatively
oriented as boundary of the region on the outside of the circle. -/
theorem roundCircleParam_orientation_reversing_on_exterior
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [IsManifold IC ∞ X]
    {F : X → ℝ} (hF : ContMDiff IC 𝓘(ℝ) ∞ F)
    (hReg : IsRegularValue IC 𝓘(ℝ) F 0) (hn : Module.finrank ℝ ℂ = 1 + 1)
    (D : PartialDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ℂ X ω)
    (r : ℝ) (hr : 0 < r) (hD : closedBall 0 r ⊆ D.source)
    (hOut : ∀ z ∈ sphere (0 : ℂ) r, 0 < fderiv ℝ (F ∘ D) z (-z)) :
    let M := {x : X // F x ≤ 0}
    let hF₁ : ContMDiff IC 𝓘(ℝ) 1 F := hF.of_le (by simp)
    letI := scalarRegularSublevelChartedSpace hF₁ hReg hn
    letI := isManifold_scalarRegularSublevel hReg hn (by simp : (1 : ℕ∞ω) ≤ ∞) hF
    letI := isManifold_boundary (n := 1) (k := 1) M
    ∀ (Γ : AddCircle (1 : ℝ) → (𝓡∂ 2).boundary M),
      MDifferentiable 𝓘(ℝ) Ibd Γ →
      (∀ t, ((Γ t).1 : X) = D (roundCircleParam r t)) →
      ∀ t, Manifold.Orientation.IsOrientationReversingAt (AddCircle.orientation 1)
        (boundaryOrientation ((complexSurfaceOrientation X).scalarRegularSublevel hF₁ hReg hn))
        Γ t := by
  intro M hF₁ Γ hΓ hEq t
  letI := scalarRegularSublevelChartedSpace hF₁ hReg hn
  let : IsManifold (𝓡∂ 2) ∞ M := isManifold_scalarRegularSublevel hReg hn (by simp) hF
  let : IsManifold Ibd 1 ((𝓡∂ 2).boundary M) := isManifold_boundary (n := 1) (k := 1) M
  let z := roundCircleParam r t
  let x := Γ t
  have hzNorm : ‖z‖ = r := by
    simp [z, roundCircleParam, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have hz : z ∈ sphere (0 : ℂ) r := mem_sphere_zero_iff_norm.2 hzNorm
  have hz₀ : z ≠ 0 := norm_pos_iff.1 (hzNorm.symm ▸ hr)
  have hzD : z ∈ D.source := hD (sphere_subset_closedBall hz)
  have hDx : D z = (x.1 : X) := (hEq t).symm
  have hd := PartialDiffeomorph.isLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω D hzD
  have hOrient := hd.isOrientationPreservingAt_complexManifoldOrientation ω
  rw [Manifold.Orientation.isOrientationPreservingAt_iff] at hOrient
  obtain ⟨A, hA, hAo⟩ := hOrient
  have hAC : _root_.Orientation.map (Fin 2) A.toLinearEquiv Complex.orientation =
      (complexSurfaceOrientation X).orientationAt (D z) := by
    rw [complexSurfaceOrientation, Manifold.Orientation.orientationAt_reindex, ← hAo,
      ← _root_.Orientation.map_reindex, orientationAt_complexManifoldOrientation_eq_complexOrientation]
    exact congrArg (_root_.Orientation.map (Fin 2) A.toLinearEquiv) reindex_complexOrientation_complex.symm
  let R := realRoundCoordinate D
  have hReal : MDifferentiableAt IC IC D z :=
    ((R.contMDiffOn_toFun.contMDiffAt (R.open_source.mem_nhds hzD))).mdifferentiableAt (by simp)
  let inc : (𝓡∂ 2).boundary M → X := fun y => y.1.1
  have hInc : MDifferentiable Ibd IC inc :=
    ((contMDiff_subtypeVal_scalarRegularSublevel hReg hn (by simp : (1 : ℕ∞ω) ≤ ∞) hF).mdifferentiable
      (by simp)).comp ((isSmoothEmbedding_subtypeVal_boundary (n := 1) (k := 1) M).contMDiff.mdifferentiable
        one_ne_zero)
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := mfderiv 𝓘(ℝ) Ibd Γ t
  have hComposition : inc ∘ Γ = D ∘ roundCircleParam r := funext hEq
  have hVel : mfderiv Ibd IC inc x (L (1 : ℝ)) = A ((2 * Real.pi) • (z * Complex.I)) := by
    have h₁ := mfderiv_comp t (hInc x) (hΓ t)
    have h₂ := mfderiv_comp t hReal
      ((contMDiff_roundCircleParam r t).mdifferentiableAt (by simp))
    rw [hComposition, h₂] at h₁
    have he := congrArg (fun E : ℝ →L[ℝ] ℂ => E (1 : ℝ)) h₁
    change mfderiv IC IC D z (mfderiv 𝓘(ℝ) IC (roundCircleParam r) t (1 : ℝ)) =
      mfderiv Ibd IC inc x (L (1 : ℝ)) at he
    rw [mfderiv_roundCircleParam_apply_one, ← hA] at he
    exact he.symm
  have hL₀ : L (1 : ℝ) ≠ 0 := by
    intro he
    let d : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℂ := mfderiv Ibd IC inc x
    have hZero : d (L (1 : ℝ)) = 0 := (congrArg d he).trans d.map_zero
    have hVel' : d (L (1 : ℝ)) = A ((2 * Real.pi) • (z * Complex.I)) := hVel
    have hAz : A ((2 * Real.pi) • (z * Complex.I)) = A 0 :=
      hVel'.symm.trans (hZero.trans A.map_zero.symm)
    exact (smul_ne_zero Real.two_pi_pos.ne' (mul_ne_zero hz₀ Complex.I_ne_zero))
      (A.injective hAz)
  have hLker (v : ℝ) (hv : L v = 0) : v = 0 := by
    have h : L v = v • L (1 : ℝ) := by simpa only [smul_eq_mul, mul_one] using L.map_smul v (1 : ℝ)
    exact (smul_eq_zero.1 (h.symm.trans hv)).resolve_right hL₀
  have hLin : Injective L := by
    intro v w h
    apply sub_eq_zero.1 (hLker _ _)
    rw [map_sub, h, sub_self]
  have hLsurj : Surjective L := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap) (by simp)).1
    exact hLin
  let B := (LinearEquiv.ofBijective L.toLinearMap ⟨hLin, hLsurj⟩).toContinuousLinearEquiv
  have hB : (B : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)) = L := by ext; rfl
  let b := (Module.Basis.singleton (Fin 1) ℝ).map B.toLinearEquiv
  obtain ⟨c, hc₀, hc₁, hc⟩ := exists_negative_radial_counterclockwise_basis hz₀ Real.two_pi_pos
  let c' := c.map A.toLinearEquiv
  let w : ℂ := A (-z)
  have hW : 0 < mvfderiv IC F (x.1 : X) w := by
    rw [← hDx]
    have h := mfderiv_comp z ((hF (D z)).mdifferentiableAt (by simp)) hReal
    have he := congrArg (fun E : ℂ →L[ℝ] ℝ => E (-z)) h
    rw [mfderiv_eq_fderiv] at he
    change fderiv ℝ (F ∘ D) z (-z) =
      mfderiv IC 𝓘(ℝ) F (D z) (mfderiv IC IC D z (-z)) at he
    rw [← hA] at he
    change (0 : ℝ) < mfderiv IC 𝓘(ℝ) F (D z) (A (-z))
    have hv : fderiv ℝ (F ∘ D) z (-z) =
        (mfderiv IC 𝓘(ℝ) F (D z) (A (-z)) : ℝ) := he
    exact lt_of_lt_of_eq (hOut z hz) hv
  have hFrame : ⇑c' = Fin.cons w (fun i => mfderiv Ibd IC inc x (b i)) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change A (c 0) = w
      exact congrArg A hc₀
    · have hj : j = 0 := Fin.eq_zero j
      subst j
      have hb : b 0 = L (1 : ℝ) := by
        change B ((Module.Basis.singleton (Fin 1) ℝ) 0) = _
        rw [Module.Basis.singleton_apply]
        exact DFunLike.congr_fun hB (1 : ℝ)
      change A (c 1) = mfderiv Ibd IC inc x (b 0)
      rw [hc₁, hb]
      exact hVel.symm
  have hNeg : c'.orientation = -(complexSurfaceOrientation X).orientationAt (x.1 : X) := by
    have hMap : c'.orientation = _root_.Orientation.map (Fin 2) A.toLinearEquiv c.orientation :=
      Module.Basis.orientation_map _ _
    refine hMap.trans ?_
    rw [← hDx, hc]
    exact (_root_.Orientation.map_neg A.toLinearEquiv Complex.orientation).trans (congrArg Neg.neg hAC)
  have hSpec := boundaryOrientation_scalarRegularSublevel_spec
    (complexSurfaceOrientation X) hF₁ hReg hn x hW b c' hFrame
  have hNe : b.orientation ≠
      (boundaryOrientation ((complexSurfaceOrientation X).scalarRegularSublevel hF₁ hReg hn)).orientationAt x :=
    fun h => (Module.Ray.ne_neg_self _) (hNeg.symm.trans (hSpec.1 h)).symm
  have he := (b.orientation_ne_iff_eq_neg _).1 hNe.symm
  rw [Manifold.Orientation.isOrientationReversingAt_iff]
  refine ⟨B, hB, ?_⟩
  rw [AddCircle.orientationAt_orientation]
  have hb : b.orientation = _root_.Orientation.map (Fin 1) B.toLinearEquiv
      (Module.Basis.singleton (Fin 1) ℝ).orientation :=
    Module.Basis.orientation_map _ _
  have hb' : b.orientation =
      -(boundaryOrientation ((complexSurfaceOrientation X).scalarRegularSublevel hF₁ hReg hn)).orientationAt x := by
    rw [he]
    exact (neg_neg b.orientation).symm
  exact hb.symm.trans hb'

end Thurston
