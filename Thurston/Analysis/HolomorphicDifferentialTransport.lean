module

public import Thurston.Analysis.HolomorphicPullbackNorm
public import Thurston.Levy.AlignedCapCoefficients

@[expose] public section

/-! # Conformal transport of finite-area quadratic differentials -/

open Set Filter Function Topology LiZhongQC
open scoped ContDiff Manifold
noncomputable section
namespace Thurston

variable {X Y Z : Type*}
  [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
  [TopologicalSpace Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]

/-- Restricting a holomorphic pullback to a curve or chart commutes
with its parametrisation. -/
theorem pbQD_diagonal_liftQDHol
    {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q) {G : Y → X}
    (hG : ∀ y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G y)
    {b : ℂ → Y} {z : ℂ} (hb : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) b z) :
    pbQD (liftQDHol q G) b z z = pbQD q (G ∘ b) z z := by
  have hAlign (y : Y) (w : ℂ) (hw : w ∈ pbDom G univ y) :
      liftQDHol q G y w = (1 : ℂ) * pbQD q G y w := by
    rw [one_mul, liftQDHol_eq hw.1]
    exact liftQD_eq_target_chart hq hw.1 (hG _) hw.2.2
  simpa only [one_mul] using
    pbQD_diagonal_eq_of_cover_alignment hq (isHolQuadDiff_liftQDHol hq hG) hG hAlign hb

/-- Holomorphic pullback is compatible with composition on the
full preferred-coordinate differential family. -/
theorem liftQDHol_comp
    {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q) {G : Y → X} {H : Z → Y}
    (hG : ∀ y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G y)
    (hH : ∀ z, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) H z) :
    liftQDHol (liftQDHol q G) H = liftQDHol q (G ∘ H) := by
  funext a z
  by_cases hz : z ∈ (chartAt ℂ a).target
  · rw [liftQDHol_eq_pbQD_chart_symm (isHolQuadDiff_liftQDHol hq hG) hH a hz,
      liftQDHol_eq_pbQD_chart_symm hq (fun z => (hG (H z)).comp z (hH z)) a hz]
    have hd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (H ∘ (chartAt ℂ a).symm) z :=
      (hH _).comp z (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ a) hz)
    exact pbQD_diagonal_liftQDHol hq hG hd
  · simp [liftQDHol, hz]

/-- Pullback along the identity returns the original differential. -/
theorem liftQDHol_id {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q) :
    liftQDHol q id = q := by
  funext a z
  by_cases hz : z ∈ (chartAt ℂ a).target
  · let e := chartAt ℂ a
    have hd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e.symm z :=
      mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ a) hz
    have hId : (fun w => e (e.symm w)) =ᶠ[𝓝 z] id := by
      filter_upwards [e.open_target.mem_nhds hz] with w hw
      exact e.right_inv hw
    rw [liftQDHol_eq_pbQD_chart_symm hq (fun _ => mdifferentiableAt_id) a hz]
    change pbQD q e.symm z z = q a z
    have h := pbQD_diagonal_in_chart hq hd a (e.map_target hz)
    change pbQD q e.symm z z = q a (e (e.symm z)) *
      deriv (fun w => e (e.symm w)) z ^ 2 at h
    simpa only [e.right_inv hz, hId.deriv_eq, deriv_id, one_pow, mul_one] using h
  · simp [liftQDHol, hz, hq.1.1 a z hz]

/-- Pullback preserves the zero coefficient family. -/
theorem liftQDHol_zero (g : Y → X) : liftQDHol 0 g = 0 := by
  funext y z
  simp [liftQDHol, liftQD]

/-- A biholomorphism preserves the norm and nonvanishing of a
holomorphic quadratic differential under transport. -/
theorem liftQDHol_homeomorph_norm_and_ne_zero
    [SecondCountableTopology X] [SecondCountableTopology Y] [Nonempty X] [Nonempty Y]
    (e : Y ≃ₜ X) (he : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e)
    (hs : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e.symm) {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q) :
    quadDiffNorm (liftQDHol q e) = quadDiffNorm q ∧ (liftQDHol q e ≠ 0 ↔ q ≠ 0) := by
  have h := liftQDHol_comp hq he hs
  have hinv : (e : Y → X) ∘ e.symm = id := funext e.apply_symm_apply
  rw [hinv, liftQDHol_id hq] at h
  have hh := quadDiffNorm_liftQDHol_le (isHolQuadDiff_liftQDHol hq he) hs e.symm.injective
  rw [h] at hh
  refine ⟨le_antisymm (quadDiffNorm_liftQDHol_le hq he e.injective) hh, ?_⟩
  constructor
  · intro hn hq₀
    exact hn (hq₀ ▸ liftQDHol_zero (e : Y → X))
  · intro hn hr₀
    rw [hr₀, liftQDHol_zero (e.symm : X → Y)] at h
    exact hn h.symm

end Thurston
