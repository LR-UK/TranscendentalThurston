module

public import Thurston.Levy.FlatCoreInRoundChart
public import Thurston.Levy.AnnulusBoundaryDirection
public import Thurston.Levy.RoundAnnulusCylinder
public import Thurston.Cylinder.MaximalDisjoint
public import TauCeti.Analysis.Complex.Annulus.Basic
public import TauCeti.Analysis.Complex.Annulus.RealBoundaryKernel

@[expose] public section

/-! # A conformally parametrised band between two flat geodesic cores -/

open Set Filter Metric Function Topology Complex LiZhongQC
open scoped Manifold ContDiff
noncomputable section

namespace Thurston

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X]

/-- A round annular coordinate on the band between the middle cores,
extended across the two analytic boundary curves. -/
structure ConformalBandBetweenFlatCores {q : X → ℂ → ℂ} {v w : ℂ}
    (D : FlatCylChart (v • q)) (E : FlatCylChart (w • q)) where
  low : ℝ
  inner : ℝ
  outer : ℝ
  high : ℝ
  low_pos : 0 < low
  low_inner : low < inner
  inner_outer : inner < outer
  outer_high : outer < high
  e : ℂ → X
  holomorphic : ∀ z ∈ annulus low high, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e z
  injective : InjOn e (annulus low high)
  inner_core : ∀ z ∈ sphere (0 : ℂ) inner, ∃ t ∈ flatStrip D.w, t.im = D.w / 2 ∧ D.F t = e z
  outer_core : ∀ z ∈ sphere (0 : ℂ) outer, ∃ t ∈ flatStrip E.w, t.im = E.w / 2 ∧ E.F t = e z

/-- The annulus between two closed flat cores has a single direction
and is contained in a regular deeper cylinder meeting both cores. -/
theorem exists_common_flatCylinder_of_conformal_band
    {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q) {v w : ℂ} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (D : FlatCylChart (v • q)) (E : FlatCylChart (w • q)) (B : ConformalBandBetweenFlatCores D E) :
    v = w ∧ ∃ F : FlatCylChart (v • q),
      (D.annulus.image ∩ F.annulus.image).Nonempty ∧ (E.annulus.image ∩ F.annulus.image).Nonempty := by
  let U := annulus B.low B.high
  let V := ball (0 : ℂ) B.outer \ closedBall 0 B.inner
  let K := closedBall (0 : ℂ) B.outer \ ball 0 B.inner
  have hi : 0 < B.inner := B.low_pos.trans B.low_inner
  have ho : 0 < B.outer := hi.trans B.inner_outer
  have hU : IsOpen U := isOpen_annulus _ _
  have hUc : IsPreconnected U := by
    have he : U = ball (0 : ℂ) B.high \ closedBall 0 B.low := by
      ext z
      simp [U, annulus, not_le, and_comm]
    rw [he]
    exact TauCeti.Complex.isPreconnected_ball_diff_closedBall B.low_pos.le B.high
  have hKU : K ⊆ U := by
    intro z hz
    have h₁ : ‖z‖ ≤ B.outer := mem_closedBall_zero_iff.1 hz.1
    have h₂ : B.inner ≤ ‖z‖ := le_of_not_gt fun h => hz.2 (mem_ball_zero_iff.2 h)
    exact ⟨B.low_inner.trans_le h₂, h₁.trans_lt B.outer_high⟩
  have hVK : V ⊆ K := fun _ hz => ⟨ball_subset_closedBall hz.1, fun h => hz.2 (ball_subset_closedBall h)⟩
  have hSi : sphere (0 : ℂ) B.inner ⊆ K := by
    intro z hz
    have h := mem_sphere_zero_iff_norm.1 hz
    exact ⟨mem_closedBall_zero_iff.2 (h.trans_le B.inner_outer.le), fun hz =>
      (mem_ball_zero_iff.1 hz).ne h⟩
  have hSo : sphere (0 : ℂ) B.outer ⊆ K := by
    intro z hz
    have h := mem_sphere_zero_iff_norm.1 hz
    exact ⟨mem_closedBall_zero_iff.2 h.le, fun hz =>
      B.inner_outer.not_ge (h ▸ (mem_ball_zero_iff.1 hz).le)⟩
  let Q (z : ℂ) := z ^ 2 * pbQD q B.e z z
  have hQ : DifferentiableOn ℂ Q U :=
    (differentiableOn_id.pow 2).mul (differentiableOn_pbQD_diagonal hq hU B.holomorphic)
  have hDpos {z : ℂ} (hz : z ∈ sphere (0 : ℂ) B.inner) : ∃ c : ℝ, 0 < c ∧ v * Q z = c :=
    D.positive_direction_of_round_core hq hU B.holomorphic B.injective hi
    (hSi.trans hKU) B.inner_core hz
  have hEpos {z : ℂ} (hz : z ∈ sphere (0 : ℂ) B.outer) : ∃ c : ℝ, 0 < c ∧ w * Q z = c :=
    E.positive_direction_of_round_core hq hU B.holomorphic B.injective ho
    (hSo.trans hKU) B.outer_core hz
  have hVW : v = w := unit_directions_eq_of_positive_annulus_boundaries hi B.inner_outer
    (hQ.continuousOn.mono hKU) (fun z hz => hQ.differentiableAt (hU.mem_nhds (hKU (hVK hz))))
    hv hw (fun _ hz => hDpos hz) (fun _ hz => hEpos hz)
  let L (z : ℂ) := v * Q z
  have hL : DifferentiableOn ℂ L U := hQ.const_mul v
  have hReal (z : ℂ) (hz : z ∈ sphere (0 : ℂ) B.inner ∪ sphere 0 B.outer) : (L z).im = 0 := by
    rcases hz with hz | hz
    · obtain ⟨c, -, hc⟩ := hDpos hz
      change (v * Q z).im = 0
      rw [hc, Complex.ofReal_im]
    · obtain ⟨c, -, hc⟩ := hEpos hz
      change (v * Q z).im = 0
      rw [hVW, hc, Complex.ofReal_im]
  obtain ⟨c, hc⟩ := TauCeti.Complex.exists_eq_ofReal_of_im_eq_zero_on_annulus_boundary
    hi.le B.inner_outer (hL.mono (hVK.trans hKU)) (hL.continuousOn.mono hKU) hReal
  have hzi : (B.inner : ℂ) ∈ sphere (0 : ℂ) B.inner := by
    simp [Complex.norm_real, Real.norm_of_nonneg hi.le]
  have hzo : (B.outer : ℂ) ∈ sphere (0 : ℂ) B.outer := by
    simp [Complex.norm_real, Real.norm_of_nonneg ho.le]
  have hcpos : 0 < c := by
    obtain ⟨a, ha, hVal⟩ := hDpos hzi
    have hEq : (a : ℂ) = (c : ℂ) := hVal.symm.trans (hc _ (hSi hzi))
    exact (Complex.ofReal_injective hEq) ▸ ha
  let z₀ : ℂ := ((B.inner + B.outer) / 2 : ℝ)
  have hzV : z₀ ∈ V := by
    have hzP : 0 < (B.inner + B.outer) / 2 := by linarith
    have hzNorm : ‖z₀‖ = (B.inner + B.outer) / 2 := by
      change ‖(((B.inner + B.outer) / 2 : ℝ) : ℂ)‖ = _
      rw [Complex.norm_real, Real.norm_of_nonneg hzP.le]
    refine ⟨mem_ball_zero_iff.2 ?_, fun h => ?_⟩
    · rw [hzNorm]
      linarith [B.inner_outer]
    · have hx := mem_closedBall_zero_iff.1 h
      rw [hzNorm] at hx
      linarith [B.inner_outer]
  have hExt : EqOn L (fun _ => (c : ℂ)) U := by
    apply (hL.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hUc (hKU (hVK hzV))
    have hNear : ∀ᶠ z in 𝓝 z₀, z ∈ V := (isOpen_ball.sdiff isClosed_closedBall).mem_nhds hzV
    exact hNear.mono fun z hz => hc z (hVK hz)
  have hq' : IsHolQuadDiff (v • q) := (holQuadDiffSubmodule _).smul_mem v hq
  obtain ⟨F, hF⟩ := exists_flatCylinder_of_round_annulus_coefficient hq' B.low_pos
    (B.low_inner.trans (B.inner_outer.trans B.outer_high)) hcpos B.holomorphic B.injective
    (fun z hz => by
      have hPB : pbQD (v • q) B.e z z = v * pbQD q B.e z z := by
        simp [pbQD, Pi.smul_apply, smul_eq_mul, mul_assoc]
      rw [hPB]
      exact (by dsimp [L, Q]; ring : z ^ 2 * (v * pbQD q B.e z z) = L z).trans (hExt hz))
  refine ⟨hVW, F, ?_, ?_⟩
  · obtain ⟨u, hu, -, hEq⟩ := B.inner_core _ hzi
    exact ⟨B.e B.inner, by rw [D.image_annulus]; exact ⟨u, hu, hEq⟩,
      hF B.inner ⟨B.low_inner, B.inner_outer.trans B.outer_high⟩⟩
  · obtain ⟨u, hu, -, hEq⟩ := B.outer_core _ hzo
    exact ⟨B.e B.outer, by rw [E.image_annulus]; exact ⟨u, hu, hEq⟩,
      hF B.outer ⟨B.low_inner.trans B.inner_outer, B.outer_high⟩⟩

end Thurston

