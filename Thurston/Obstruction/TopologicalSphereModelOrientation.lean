module

public import Thurston.Obstruction.TopologicalTotalSphereModel
public import Thurston.Topology.SphereQuasiconformalOrientation

@[expose] public section

/-! # Orientation in the holomorphic sphere model -/

open Set Function Filter Topology SurfaceDynamics LiZhongQC TauCeti TauCeti.RiemannSurface
open scoped Manifold ContDiff Matrix MatrixGroups
noncomputable section
namespace Thurston

local instance topologicalSphereModelOrientationChartedSpace : ChartedSpace ℂ (OnePoint ℂ) :=
  OnePoint.instChartedSpace

local notation "Sphere" => OnePoint ℂ

/-- The image of a sufficiently small positive coordinate circle has winding
number one about the image of its centre. We will use this at a regular point. -/
def HasPositiveLocalWinding (f : Sphere → Sphere) (x : Sphere) : Prop :=
  ∃ r > 0, ∀ ρ : ℝ, 0 < ρ → ρ < r → ∀ L : ℝ → ℂ, ContinuousOn L (Icc 0 1) →
    (∀ t ∈ Icc (0 : ℝ) 1,
      Complex.exp (L t) =
        localMapExpr f x (chartAt ℂ x x + ρ * Complex.exp (2 * Real.pi * Complex.I * t)) -
          localMapExpr f x (chartAt ℂ x x)) →
    L 1 - L 0 = 2 * Real.pi * Complex.I

/-- At a regular point, the winding condition follows directly from the
positive orientation of the local expression in conformal coordinates. -/
theorem hasPositiveLocalWinding_of_sensePreserving
    {f : Sphere → Sphere} {x : Sphere} {U : Set ℂ}
    (hU : IsOpen U) (hCenter : chartAt ℂ x x ∈ U)
    (hCont : ContinuousOn (localMapExpr f x) U) (hInj : InjOn (localMapExpr f x) U)
    (hPos : IsSensePreserving (localMapExpr f x) U) :
    HasPositiveLocalWinding f x :=
  rc_hloc_of_sensePreserving hU hCont hInj hPos hCenter

/-- Local positive winding at any point detects the orientation of a sphere
homeomorphism. Move that point to zero by a Möbius transformation and use
the normalized sphere homotopy. -/
theorem positiveSphereHomeomorph_of_positiveLocalWinding
    (β : Sphere ≃ₜ Sphere) {x : Sphere} (hw : HasPositiveLocalWinding β x) :
    PositiveSphereHomeomorph β := by
  classical
  obtain ⟨y, hy⟩ := exists_ne x
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset ({x, y} : Finset Sphere)
  have hzx : z ≠ x := fun h => hz (by simp [h])
  have hzy : z ≠ y := fun h => hz (by simp [h])
  obtain ⟨C, hC, _, _⟩ := RiemannDynamics.exists_gl_smul_eq_zero_one_infty hy.symm hzx.symm hzy.symm
  obtain ⟨γ, hγ⟩ := s24q_mb_gl_sl C
  obtain ⟨c, hc, hcHolo⟩ := s24q_mb_homeo γ
  have hc₀ : c x = ((0 : ℂ) : Sphere) := by rw [hc, hγ, hC]
  rw [chartedSpaceSphere_eq_onePoint] at hcHolo
  have hW₀ := s24q_lm_pre c hcHolo β x hw
  rw [hc₀] at hW₀
  let δ := c.symm.trans β
  have hMob := s24q_sphere_homotopic_mobius δ
  rw [chartedSpaceSphere_eq_onePoint] at hMob
  obtain ⟨Γ, H, h₀, h₁⟩ := hMob hW₀
  have hδ : PositiveSphereHomeomorph δ :=
    (show (δ : C(Sphere, Sphere)).Homotopic (⟨mobiusSL Γ, k22_t_continuous Γ⟩ : C(Sphere, Sphere))
      from ⟨⟨H, h₀, h₁⟩⟩).trans (mobiusSL_homotopic_id Γ)
  have hcPos : PositiveSphereHomeomorph c := by
    have h : (c : C(Sphere, Sphere)) = ⟨mobiusSL γ, k22_t_continuous γ⟩ := ContinuousMap.ext hc
    unfold PositiveSphereHomeomorph
    rw [h]
    exact mobiusSL_homotopic_id γ
  have h := hcPos.trans hδ
  have hβ : c.trans δ = β := Homeomorph.ext fun y => by
    change β (c.symm (c y)) = β y
    rw [c.symm_apply_apply]
  rwa [hβ] at h

/-- A positive local winding at a regular point transfers to the source
homeomorphism of an independent holomorphic sphere model. -/
theorem positiveSphereHomeomorph_of_holomorphic_sphere_model
    {f : Sphere → Sphere} (hf : Continuous f) (β : Sphere ≃ₜ Sphere)
    (G : FiniteHolomorphicMap Sphere Sphere) (hEq : ∀ y, G (β y) = f y)
    {x : Sphere} (hLocal : IsLocalPowerAt f x 1) (hW : HasPositiveLocalWinding f x) :
    PositiveSphereHomeomorph β := by
  obtain ⟨φ, ψ, hx, hMap, _, _, hPow⟩ := TauCeti.isLocalPowerAt_iff.1 hLocal
  have hFInj : InjOn f φ.source := by
    intro y hy z hz he
    have hPower (w : Sphere) (hw : w ∈ φ.source) : ψ (f w) = φ w := by
      simpa only [φ.left_inv hw, pow_one] using hPow (φ w) (φ.map_source hw)
    apply φ.injOn hy hz
    rw [← hPower y hy, ← hPower z hz, he]
  let D : Set ℂ := localMapDomain f x ∩ (chartAt ℂ x).symm ⁻¹' φ.source
  let V : Set ℂ := localMapDomain G (β x) ∩ (chartAt ℂ (β x)).symm ⁻¹' (β '' φ.source)
  let U : Set ℂ := localMapDomain β x ∩ D
  have hD : IsOpen D := by
    change IsOpen (((chartAt ℂ x).target ∩ _) ∩ _)
    rw [inter_assoc, ← preimage_inter]
    exact (chartAt ℂ x).isOpen_inter_preimage_symm
      (((chartAt ℂ (f x)).open_source.preimage hf).inter φ.open_source)
  have hV : IsOpen V := by
    change IsOpen (((chartAt ℂ (β x)).target ∩ _) ∩ _)
    rw [inter_assoc, ← preimage_inter]
    exact (chartAt ℂ (β x)).isOpen_inter_preimage_symm
      (((chartAt ℂ (G (β x))).open_source.preimage G.holomorphic.continuous).inter
        (β.isOpenMap _ φ.open_source))
  have hU : IsOpen U := (s23_localMapDomain_isOpen β.continuous x).inter hD
  have hxD : chartAt ℂ x x ∈ D :=
    ⟨(s23_h_center f x).1, by
      change (chartAt ℂ x).symm (chartAt ℂ x x) ∈ φ.source
      rwa [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)]⟩
  have hxU : chartAt ℂ x x ∈ U := ⟨(s23_h_center β x).1, hxD⟩
  have hGInj : InjOn G (β '' φ.source) := by
    rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ he
    rw [hEq, hEq] at he
    exact congrArg β (hFInj hy hz he)
  have hExprInj {g : Sphere → Sphere} {a : Sphere} {B : Set Sphere} (h : InjOn g B) :
      InjOn (localMapExpr g a) (localMapDomain g a ∩ (chartAt ℂ a).symm ⁻¹' B) := by
    intro y hy z hz he
    apply (chartAt ℂ a).symm.injOn hy.1.1 hz.1.1
    apply h hy.2 hz.2
    exact (chartAt ℂ (g a)).injOn hy.1.2 hz.1.2 he
  have hxV : localMapExpr β x (chartAt ℂ x x) ∈ V := by
    rw [(s23_h_center β x).2]
    refine ⟨(s23_h_center (G : Sphere → Sphere) (β x)).1, ?_⟩
    change (chartAt ℂ (β x)).symm (chartAt ℂ (β x) (β x)) ∈ β '' φ.source
    rw [(chartAt ℂ (β x)).left_inv (mem_chart_source ℂ (β x))]
    exact mem_image_of_mem β hx
  apply positiveSphereHomeomorph_of_positiveLocalWinding β
  refine s24q_lg_winding_conj' (F := localMapExpr β x) (h := localMapExpr f x)
    (ψ₀ := id) (ψ₁ := localMapExpr G (β x)) (z₀ := chartAt ℂ x x) (U := U) (V := V)
    (D := D) hU hxU hV hD differentiableOn_id (Set.injOn_id U)
    ((s24q_lm_differentiableOn G.holomorphic (β x)).mono inter_subset_left) (hExprInj hGInj)
    ((s24q_lm_continuousOn β β.continuous x).continuousAt
      ((s23_localMapDomain_isOpen β.continuous x).mem_nhds hxU.1))
    hxV (fun z hz => hz.2) ?_
    ((s24q_lm_continuousOn f hf x).mono inter_subset_left) (hExprInj hFInj) hW
  intro z hz _
  have hβChart := hz.1.2
  change β ((chartAt ℂ x).symm z) ∈ (chartAt ℂ (β x)).source at hβChart
  simp only [localMapExpr, id_eq, (chartAt ℂ (β x)).left_inv hβChart, hEq]

end Thurston
