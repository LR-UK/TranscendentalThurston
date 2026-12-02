module

public import Thurston.Topology.OrientedSphereMarkings
public import Thurston.Teichmuller.SphereCharts
public import LiZhongQC.Lemmas.LowGenusQC
public import TauCeti.Topology.Algebra.Projectivization.Action
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Projectivization
public import Jacobians.MappingDegree.PathConnectedComplFinite

@[expose] public section

/-! # Orientation of quasiconformal sphere homeomorphisms -/

open Set Function Filter Topology Matrix LiZhongQC
open scoped ContDiff Manifold MatrixGroups LinearAlgebra.Projectivization
noncomputable section
namespace Thurston

local instance instChartedSpaceComplexOnePointSphereQCOrientation :
    ChartedSpace ℂ (OnePoint ℂ) := OnePoint.instChartedSpace
local notation "Sphere" => OnePoint ℂ

/-- Möbius transformations are homotopic to the identity. The
matrix line between the identity and a representative becomes
singular at finitely many complex parameter values, which a
path between the endpoints can avoid. -/
theorem mobiusSL_homotopic_id (γ : SL(2, ℂ)) :
    (⟨mobiusSL γ, k22_t_continuous γ⟩ : C(Sphere, Sphere)).Homotopic
      (ContinuousMap.id Sphere) := by
  classical
  let A : Matrix (Fin 2) (Fin 2) ℂ := γ
  let M (z : ℂ) := 1 + z • (A - 1)
  let P : Polynomial ℂ :=
    ((1 : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) +
      (Polynomial.X : Polynomial ℂ) • (A - 1).map (Polynomial.C : ℂ →+* Polynomial ℂ)).det
  have hPM (z : ℂ) : P.eval z = (M z).det := by
    unfold P
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [M, mul_comm z, hij]
  have hM0 : M 0 = 1 := by simp [M]
  have hM1 : M 1 = A := by simp [M]
  have hA : A.det = 1 := γ.2
  have hP : P ≠ 0 := by
    intro h
    have he := hPM 0
    rw [h, Polynomial.eval_zero, hM0, Matrix.det_one] at he
    exact zero_ne_one he
  let V := {z : ℂ | Polynomial.IsRoot P z}ᶜ
  have hV0 : 0 ∈ V := by
    change ¬ P.eval (0 : ℂ) = 0
    rw [hPM, hM0, Matrix.det_one]
    exact one_ne_zero
  have hV1 : 1 ∈ V := by
    change ¬ P.eval (1 : ℂ) = 0
    rw [hPM, hM1, hA]
    exact one_ne_zero
  have hV : IsPathConnected V :=
    Jacobians.Discharge.Manifold.isPathConnected_compl_finite_of_connected_chartedSpace_complex
      (Polynomial.finite_setOfPred_isRoot hP) ⟨0, hV0⟩
  obtain ⟨σ, hσ⟩ := hV.joinedIn 0 hV0 1 hV1
  have hd (t : unitInterval) : (M (σ t)).det ≠ 0 := by
    rw [← hPM]
    exact hσ t
  let G (t : unitInterval) : GL (Fin 2) ℂ := Matrix.GeneralLinearGroup.mkOfDetNeZero (M (σ t)) (hd t)
  let e := OnePoint.equivProjectivization ℂ
  have hM : Continuous M := by
    unfold M
    fun_prop
  have hAct : Continuous (fun p : unitInterval × ℙ ℂ (Fin 2 → ℂ) =>
      Projectivization.linearProjection (M (σ p.1)).mulVecLin p.2) := by
    apply continuous_iff_continuousAt.mpr
    rintro ⟨s, v⟩
    have hn : (M (σ s)).mulVecLin v.rep ≠ 0 := by
      simpa [G, Units.smul_def] using (smul_ne_zero_iff_ne (G s)).2 v.rep_ne_zero
    have hCont : Continuous (fun p : unitInterval × (Fin 2 → ℂ) =>
        (M (σ p.1)).mulVecLin p.2) :=
      (((hM.comp σ.continuous).comp continuous_fst).matrix_mulVec continuous_snd)
    exact Projectivization.continuousAt_linearProjection (G := fun t => (M (σ t)).mulVecLin)
      hCont ((Projectivization.mem_linearProjectionDomain_iff (M (σ s)).mulVecLin).mpr hn)
  let F (p : unitInterval × Sphere) :=
    e.symm (Projectivization.linearProjection (M (σ p.1)).mulVecLin (e p.2))
  have hF : Continuous F := OnePoint.contMDiff_equivProjectivization_symm.continuous.comp
    (hAct.comp (continuous_fst.prodMk (OnePoint.contMDiff_equivProjectivization.continuous.comp continuous_snd)))
  have hRead (t : unitInterval) (x : Sphere) : F (t, x) = G t • x := by
    let p := e x
    have hn : (M (σ t)).mulVecLin p.rep ≠ 0 := by
      simpa [G, Units.smul_def] using (smul_ne_zero_iff_ne (G t)).2 p.rep_ne_zero
    have heq : Projectivization.linearProjection (M (σ t)).mulVecLin p = G t • p := by
      conv_lhs => rw [← Projectivization.mk_rep p]
      conv_rhs => rw [← Projectivization.mk_rep p, Projectivization.smul_mk]
      rw [Projectivization.linearProjection_mk _ _ hn]
      rfl
    change e.symm (Projectivization.linearProjection (M (σ t)).mulVecLin p) = _
    rw [heq, Equiv.smul_def e]
  have hG0 : G 0 = 1 := Units.ext (by change M (σ 0) = 1; rw [σ.source, hM0])
  have hG1 : G 1 = Matrix.SpecialLinearGroup.toGL γ :=
    Units.ext (by change M (σ 1) = A; rw [σ.target, hM1])
  refine ContinuousMap.Homotopic.symm ⟨⟨⟨F, hF⟩, ?_, ?_⟩⟩
  · intro x
    change F (0, x) = x
    rw [hRead, hG0, one_smul]
  · intro x
    change F (1, x) = mobiusSL γ x
    rw [hRead, hG1]
    exact (k22_t_mobiusSL_eq_smul γ x).symm

/-- A quasiconformal sphere homeomorphism has positive orientation. -/
theorem positiveSphereHomeomorph_of_isQuasiconformal
    (h : Sphere ≃ₜ Sphere) (hh : IsQuasiconformal h) : PositiveSphereHomeomorph h := by
  obtain ⟨K, hK⟩ := hh
  let x : Sphere := (0 : ℂ)
  have hQC := hK.2 x
  have hInj := s23_c1_injOn_localMapExpr h.injective x
  have hCenter := (s23_h_center h x).1
  have hW := rc_hloc_of_sensePreserving hQC.1 hQC.2.2.1.1 hInj hQC.isSensePreserving hCenter
  have hMob := s24q_sphere_homotopic_mobius h
  rw [chartedSpaceSphere_eq_onePoint] at hMob
  obtain ⟨γ, H, h0, h1⟩ := hMob
    (by simpa only [x, localExpr, localMapExpr, Function.comp_apply] using hW)
  have hHom : (h : C(Sphere, Sphere)).Homotopic
      (⟨mobiusSL γ, k22_t_continuous γ⟩ : C(Sphere, Sphere)) :=
    ⟨⟨H, h0, h1⟩⟩
  exact hHom.trans (mobiusSL_homotopic_id γ)

end Thurston

