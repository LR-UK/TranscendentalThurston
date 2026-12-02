module

public import Thurston.Analysis.PushforwardLocal
public import Thurston.Analysis.ProjectionChangeOfVariables
public import Thurston.Cylinder.LiftQD

@[expose] public section

/-! # Exact angular projection under actual holomorphic inverse branches -/

open Set Filter Topology Function LiZhongQC
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

variable {Y X : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
  [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

/-- In any preferred chart containing the inverse image, the diagonal
pullback area coefficient has the usual holomorphic square factor. -/
theorem pbQD_diagonal_in_chart {r : Y → ℂ → ℂ} (hr : IsHolQuadDiff r)
    {b : ℂ → Y} {z : ℂ} (hb : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) b z)
    (y : Y) (hy : b z ∈ (chartAt ℂ y).source) :
    let B := fun w => chartAt ℂ y (b w)
    pbQD r b z z = r y (B z) * deriv B z ^ 2 := by
  have hch : chartAt ℂ z = OpenPartialHomeomorph.refl ℂ := chartAt_self_eq
  have hz : z ∈ (chartAt ℂ z).target := by rw [hch]; simp
  have hz' : (chartAt ℂ z).symm z = z := by rw [hch]; rfl
  have he := liftQD_eq_target_chart hr hz
    (show MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) b ((chartAt ℂ z).symm z) by rwa [hz']) (y₀ := y)
    (by rwa [hz'])
  have hel : liftQD r b z z = pbQD r b z z := by
    unfold liftQD pbQD pbLocal
    rw [hz']
    rfl
  rw [hel, hch] at he
  exact he

/-- Under an actual holomorphic inverse branch, projection along the base
quadratic direction pulls back to the projection along its genuine lift,
with the planar holomorphic area factor. -/
theorem quadraticProjection_inverseBranch {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q)
    {r : Y → ℂ → ℂ} (hr : IsHolQuadDiff r) {G : Y → X} (a : X) {z : ℂ}
    (hz : z ∈ (chartAt ℂ a).target) {b : ℂ → Y} (hb : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) b z)
    (hG : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G (b z))
    (hproj : G ∘ b =ᶠ[𝓝 z] (chartAt ℂ a).symm)
    (y : Y) (hy : b z ∈ (chartAt ℂ y).source) :
    let B := fun w => chartAt ℂ y (b w)
    quadraticProjection (q a z) (pbQD r b z z) =
      ‖deriv B z‖ ^ 2 * quadraticProjection (liftQD q G y (B z)) (r y (B z)) := by
  intro B
  have hB := (chartAt ℂ y).map_source hy
  have he : (chartAt ℂ y).symm (B z) = b z := (chartAt ℂ y).left_inv hy
  have hg : G (b z) = (chartAt ℂ a).symm z := hproj.self_of_nhds
  have hs : G ((chartAt ℂ y).symm (B z)) ∈ (chartAt ℂ a).source := by
    rw [he, hg]
    exact (chartAt ℂ a).map_target hz
  have hd := liftQD_eq_target_chart hq hB
    (show MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G ((chartAt ℂ y).symm (B z)) by rwa [he]) hs
  rw [he, hg, (chartAt ℂ a).right_inv hz] at hd
  have hD : liftQD q G y (B z) * deriv B z ^ 2 = q a z := by
    change liftQD q G y (B z) = q a z * deriv (MS.pairExpr G y a) (B z) ^ 2 at hd
    rw [hd, mul_assoc, ← mul_pow, deriv_pairExpr_mul_deriv_inverseBranch a hz hb hG hproj y hy,
      one_pow, mul_one]
  have hr' := pbQD_diagonal_in_chart hr hb y hy
  rw [← hD, hr', quadraticProjection_mul, norm_pow]

/-- Pulling back along a parametrised inverse sheet and through its
projection agrees with pulling back in the source chart of the sheet. -/
theorem pbQD_diagonal_comp_eq_liftQD
    {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q)
    {G : Y → X} {b : ℂ → Y} {z : ℂ}
    (hb : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) b z)
    (hG : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G (b z))
    (y : Y) (hy : b z ∈ (chartAt ℂ y).source) :
    let B := fun u => chartAt ℂ y (b u)
    pbQD q (G ∘ b) z z = liftQD q G y (B z) * deriv B z ^ 2 := by
  intro B
  let a := G (b z)
  let T (u : ℂ) := chartAt ℂ a (G ((chartAt ℂ y).symm u))
  have hU : B z ∈ (chartAt ℂ y).target := (chartAt ℂ y).map_source hy
  have hInv : (chartAt ℂ y).symm (B z) = b z := (chartAt ℂ y).left_inv hy
  have hBd : DifferentiableAt ℂ B z := mdifferentiableAt_iff_differentiableAt.1
    ((mdifferentiableAt_atlas (chart_mem_atlas ℂ y) hy).comp z hb)
  have hTd : DifferentiableAt ℂ T (B z) := by
    apply mdifferentiableAt_iff_differentiableAt.1
    have hinv : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (chartAt ℂ y).symm (B z) :=
      mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ y) hU
    have hG' : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G ((chartAt ℂ y).symm (B z)) := hInv.symm ▸ hG
    have hAt : G ((chartAt ℂ y).symm (B z)) ∈ (chartAt ℂ a).source := by
      rw [hInv]
      exact mem_chart_source ℂ a
    exact (mdifferentiableAt_atlas (chart_mem_atlas ℂ a) hAt).comp (B z) (hG'.comp _ hinv)
  have hEq : T ∘ B =ᶠ[𝓝 z] fun u => chartAt ℂ a ((G ∘ b) u) := by
    filter_upwards [hb.continuousAt.eventually ((chartAt ℂ y).open_source.mem_nhds hy)] with u hu
    change chartAt ℂ a (G ((chartAt ℂ y).symm (chartAt ℂ y (b u)))) =
      chartAt ℂ a (G (b u))
    rw [(chartAt ℂ y).left_inv hu]
  have hDer : deriv (fun u => chartAt ℂ a ((G ∘ b) u)) z = deriv T (B z) * deriv B z :=
    (((hTd.hasDerivAt.comp z hBd.hasDerivAt).congr_of_eventuallyEq hEq.symm).deriv)
  have hPB := pbQD_diagonal_in_chart hq (hG.comp z hb) a (mem_chart_source ℂ a)
  have hL := liftQD_eq_target_chart hq hU
    (show MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G ((chartAt ℂ y).symm (B z)) by rwa [hInv])
    (y₀ := a) (by rw [hInv]; exact mem_chart_source ℂ a)
  change liftQD q G y (B z) =
    q a (chartAt ℂ a (G ((chartAt ℂ y).symm (B z)))) * deriv T (B z) ^ 2 at hL
  rw [hInv] at hL
  rw [hPB, hDer, hL, mul_pow, mul_assoc]
  rfl

/-- The diagonal pullback uses just the germ of the map at the
parameter point. -/
theorem pbQD_diagonal_congr_of_eventuallyEq {q : X → ℂ → ℂ} {e a : ℂ → X} {z : ℂ}
    (h : e =ᶠ[𝓝 z] a) : pbQD q e z z = pbQD q a z z := by
  have hz : e z = a z := h.self_of_nhds
  have he : pbLocal e z =ᶠ[𝓝 z] pbLocal a z := by
    filter_upwards [h] with w hw
    simpa only [pbLocal, chartAt_complex, Function.comp_apply, OpenPartialHomeomorph.refl_symm,
      OpenPartialHomeomorph.refl_apply, id_eq, hz] using congrArg (chartAt ℂ (a z)) hw
  rw [pbQD, pbQD, hz, he.self_of_nhds, he.deriv_eq]

/-- The angular projection has the same exact change of variables in
an arbitrary holomorphic target parametrisation. -/
theorem quadraticProjection_inverse_parametrisation
    {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q) {r : Y → ℂ → ℂ} (hr : IsHolQuadDiff r)
    {G : Y → X} {b : ℂ → Y} {e : ℂ → X} {z : ℂ}
    (hb : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) b z)
    (hG : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G (b z))
    (he : G ∘ b =ᶠ[𝓝 z] e) (y : Y) (hy : b z ∈ (chartAt ℂ y).source) :
    let B := fun u => chartAt ℂ y (b u)
    quadraticProjection (pbQD q e z z) (pbQD r b z z) =
      ‖deriv B z‖ ^ 2 * quadraticProjection (liftQD q G y (B z)) (r y (B z)) := by
  rw [← pbQD_diagonal_congr_of_eventuallyEq (q := q) he, pbQD_diagonal_comp_eq_liftQD hq hb hG y hy,
    pbQD_diagonal_in_chart hr hb y hy, quadraticProjection_mul, norm_pow]

end Thurston
