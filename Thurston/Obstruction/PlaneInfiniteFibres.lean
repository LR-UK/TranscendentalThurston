module

public import Thurston.Obstruction.ParabolicMeromorphicCriterion
public import Thurston.Cylinder.RayTeichBase
public import TauCeti.Topology.Covering.Degree

@[expose] public section

/-! # Infinite fibres throughout the regular target of a one-puncture sphere map -/

open Set Function Topology Metric SurfaceDynamics LiZhongQC
open scoped Manifold ContDiff Classical
noncomputable section
namespace Thurston

local instance instChartedSpaceComplexOnePointPlaneInfiniteFibres : ChartedSpace ℂ (OnePoint ℂ) := OnePoint.instChartedSpace
local notation "Sphere" => OnePoint ℂ

/-- An infinite fibre of a one-puncture sphere map supplies infinite fibres
at all unmarked values. This uses only constancy of covering degree and
connectedness of the punctured source and target. -/
theorem infinite_fibres_of_plane
    {f : LocalMap Sphere} {A : Finset Sphere} (h : PullbackHyp (A : Set Sphere) f)
    (hex : ¬ IsExceptionalType 0 A.card 0)
    (hsource : (f.source : Set Sphere) = {OnePoint.infty}ᶜ)
    {y : Sphere} (hy : y ∉ (A : Set Sphere))
    (hinf : ((f.source : Set Sphere) ∩ f.totalize ⁻¹' {y}).Infinite) :
    ∀ x₀ ∈ (f.source : Set Sphere), ∀ w ∉ (A : Set Sphere),
      {x | x ∈ connectedComponentIn (f.source : Set Sphere) x₀ ∧ f.totalize x = w}.Infinite := by
  let B : Set Sphere := (A : Set Sphere)ᶜ
  let V := regDomain f (A : Set Sphere)
  let p (z : V) : B := ⟨f.totalize z, z.2.2⟩
  have hp : IsCoveringMap p := isCoveringMap_regularDomain_endpoint f h.singularValues
  have hg := hasGenus_zero_of_homeomorph_onePoint_complex (Homeomorph.refl Sphere)
  obtain ⟨π, hπ⟩ := exists_isHoloDiscCover_punctured (X := LZBridge.closedRS Sphere) A hg rfl hex
  have hpath : IsPathConnected B := by
    have he : π '' ball (0 : ℂ) 1 = B := by
      ext b
      exact ⟨fun ⟨z, hz, he⟩ => he ▸ hπ.not_mem z (mem_ball_zero_iff.1 hz),
        fun hb => by
          obtain ⟨z, hz, he⟩ := hπ.surj b hb
          exact ⟨z, mem_ball_zero_iff.2 hz, he⟩⟩
    rw [← he]
    exact ((convex_ball (0 : ℂ) 1).isPathConnected (nonempty_ball.2 zero_lt_one)).image'
      (fun z hz => (hπ.continuousAt (mem_ball_zero_iff.1 hz)).continuousWithinAt)
  let : PathConnectedSpace B := isPathConnected_iff_pathConnectedSpace.1 hpath
  let y₀ : B := ⟨y, hy⟩
  let fibre (b : B) := ((f.source : Set Sphere) ∩ f.totalize ⁻¹' {(b : Sphere)})
  let e (b : B) : fibre b ≃ (p ⁻¹' {b}) :=
    { toFun := fun z => ⟨⟨z, z.2.1, fun hz => b.2 (z.2.2 ▸ hz)⟩, Subtype.ext z.2.2⟩
      invFun := fun z => ⟨z.1, z.1.2.1, congrArg Subtype.val z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hdegree (b : B) : Cardinal.mk (fibre b) = Cardinal.mk (fibre y₀) :=
    (Cardinal.mk_congr (e b)).trans ((hp.isLocallyConstant_cardinalMk_fiber.apply_eq_of_preconnectedSpace b y₀).trans
      (Cardinal.mk_congr (e y₀)).symm)
  have hSrc : IsPreconnected (f.source : Set Sphere) := by
    have hs : (f.source : Set Sphere) = range (OnePoint.some : ℂ → Sphere) := by
      ext b
      rw [hsource]
      exact ⟨fun hb => OnePoint.ne_infty_iff_exists.1 hb, fun ⟨z, he⟩ => he ▸ OnePoint.coe_ne_infty z⟩
    rw [hs]
    have hPath : IsPathConnected (range (OnePoint.some : ℂ → Sphere)) :=
      isPathConnected_range OnePoint.continuous_coe
    exact hPath.isConnected.isPreconnected
  intro x₀ hx₀ w hw
  rw [hSrc.connectedComponentIn hx₀]
  change (fibre ⟨w, hw⟩).Infinite
  let : Infinite (fibre y₀) := hinf.to_subtype
  apply Set.infinite_coe_iff.1
  exact Infinite.of_injective (Cardinal.eq.mp (hdegree ⟨w, hw⟩).symm).some
    (Cardinal.eq.mp (hdegree ⟨w, hw⟩).symm).some.injective

end Thurston

