module

public import Thurston.Levy.FlatCoreInRoundChart
public import Thurston.Levy.PlanarVerticalBoundary
public import Thurston.Levy.BorderedQuadraticIndex
public import Thurston.Topology.RoundBand

@[expose] public section

/-! # Quadratic tangent winding on a flat cylinder -/

open Set Metric Function Topology LiZhongQC
open scoped Manifold ContDiff
noncomputable section
namespace Thurston

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] {A : Finset X}
  {q : puncturedOpens A → ℂ → ℂ}

/-- A round collar parametrising a horizontal leaf of a regular flat
cylinder has strictly negative quadratic tangent values. -/
theorem FlatCylChart.tangentValue_neg_of_radial_collar
    (D : FlatCylChart q) (hq : IsHolQuadDiff q) {K : Set X}
    {γ : C(Circle, puncturedOpens A)} (C : HolomorphicCapBoundary (K := K) γ)
    (hRadial : ∀ z ∈ sphere (0 : ℂ) C.radius,
      ∃ w ∈ D.annulus.dom, ‖w‖ = C.radius ∧ D.annulus.e w = C.chart z)
    (z : Circle) : ∃ a : ℝ, 0 < a ∧ C.tangentValue q z = -(a : ℂ) := by
  have he : q = (1 : ℂ) • q := (one_smul ℂ q).symm
  let E : FlatCylChart ((1 : ℂ) • q) := cast (congrArg FlatCylChart he) D
  have hFields {q₁ q₂ : puncturedOpens A → ℂ → ℂ} (h : q₁ = q₂) (F : FlatCylChart q₁) :
      (cast (congrArg FlatCylChart h) F).w = F.w ∧
        (cast (congrArg FlatCylChart h) F).F = F.F := by subst q₂; exact ⟨rfl, rfl⟩
  have hEF : E.w = D.w ∧ E.F = D.F := hFields he D
  have hDom : sphere (0 : ℂ) C.radius ⊆ C.dom := by
    rw [sphere_zero_eq_range_mul_circle C.radius_pos]
    rintro _ ⟨w, rfl⟩
    exact C.circle_mem w
  let H := -(D.ℓ / (2 * Real.pi)) * Real.log C.radius
  have hLift (w : ℂ) (hw : w ∈ sphere (0 : ℂ) C.radius) :
      ∃ v ∈ flatStrip E.w, v.im = H ∧ E.F v = C.chart w := by
    obtain ⟨x, hx, hNorm, hChart⟩ := hRadial w hw
    let v := stripCoord D.ℓ x
    refine ⟨v, hEF.1.symm ▸ stripCoord_mem D.hℓ hx, ?_, ?_⟩
    · change (stripCoord D.ℓ x).im = H
      rw [stripCoord_im, hNorm]
    · rw [hEF.2]
      exact hChart
  let w := (C.radius : ℂ) * (z : ℂ)
  have hw : w ∈ sphere (0 : ℂ) C.radius := by
    rw [sphere_zero_eq_range_mul_circle C.radius_pos]
    exact mem_range_self z
  obtain ⟨a, ha, heq⟩ := E.positive_direction_of_round_core hq C.open_dom C.holomorphic
    C.injective C.radius_pos hDom hLift hw
  have heq' : w ^ 2 * pbQD q C.chart w w = (a : ℂ) := by simpa only [one_mul] using heq
  refine ⟨a, ha, ?_⟩
  change pbQD q C.chart w w * (Complex.I * w) ^ 2 = -(a : ℂ)
  calc
    _ = -(w ^ 2 * pbQD q C.chart w w) := by rw [mul_pow, Complex.I_sq]; ring
    _ = _ := congrArg Neg.neg heq'

/-- The tangent evaluations on a regular cylinder boundary form a
continuous nonzero loop of degree zero. -/
theorem exists_degree_zero_tangentValue_of_radial_collar
    (D : FlatCylChart q) (hq : IsHolQuadDiff q) {K : Set X}
    {γ : C(Circle, puncturedOpens A)} (C : HolomorphicCapBoundary (K := K) γ)
    (hRadial : ∀ z ∈ sphere (0 : ℂ) C.radius,
      ∃ w ∈ D.annulus.dom, ‖w‖ = C.radius ∧ D.annulus.e w = C.chart z) :
    ∃ u : C(Circle, {w : ℂ // w ≠ 0}),
      (∀ z, (u z : ℂ) = C.tangentValue q z) ∧ nonzeroLoopDegree u = 0 := by
  let W (z : Circle) := (C.radius : ℂ) * (z : ℂ)
  have hW : Continuous W := continuous_const.mul continuous_subtype_val
  have hCoef : Continuous (fun z : Circle => pbQD q C.chart (W z) (W z)) :=
    (differentiableOn_pbQD_diagonal hq C.open_dom C.holomorphic).continuousOn.comp_continuous
      hW C.circle_mem
  have hc : Continuous (C.tangentValue q) :=
    hCoef.mul ((continuous_const.mul hW).pow 2)
  have hneg := D.tangentValue_neg_of_radial_collar hq C hRadial
  have hne (z : Circle) : C.tangentValue q z ≠ 0 := by
    obtain ⟨a, ha, he⟩ := hneg z
    rw [he]
    exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr ha.ne')
  let u : C(Circle, {w : ℂ // w ≠ 0}) :=
    ⟨fun z => ⟨C.tangentValue q z, hne z⟩, hc.subtype_mk _⟩
  exact ⟨u, fun _ => rfl, nonzeroLoopDegree_eq_zero_of_negative_real u hneg⟩

end Thurston

