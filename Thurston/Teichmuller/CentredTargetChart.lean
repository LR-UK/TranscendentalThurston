module

public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.GroupWithZero

@[expose] public section

/-! # Centred unit-disc charts in an analytic surface -/

open Set Metric Topology Function
open scoped Manifold ContDiff

noncomputable section
namespace Thurston

/-- Any neighbourhood of a point on a Riemann surface contains the
source of a centred holomorphic unit-disc coordinate. -/
theorem exists_centred_targetDiscChart
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    {y : Y} {U : Set Y} (hU : IsOpen U) (hy : y ∈ U) :
    ∃ b : OpenPartialHomeomorph Y ℂ, y ∈ b.source ∧ b.source ⊆ U ∧
      b.target = ball 0 1 ∧ b y = 0 ∧ b ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Y := by
  let e := chartAt ℂ y
  let c := e y
  have hy₀ : y ∈ e.source := mem_chart_source ℂ y
  have hc : c ∈ e.target ∩ e.symm ⁻¹' U :=
    ⟨e.map_source hy₀, by change e.symm (e y) ∈ U; rwa [e.left_inv hy₀]⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    ((e.isOpen_inter_preimage_symm hU).mem_nhds hc)
  let V := e.source ∩ e ⁻¹' ball c r
  have hV : IsOpen V := e.isOpen_inter_preimage isOpen_ball
  let e₀ := e.restr V
  have heₛ : e₀.source = V := by
    rw [e.restr_source' V hV]
    exact inter_eq_right.2 inter_subset_left
  have heₜ : e₀.target = ball c r := by
    rw [← e₀.image_source_eq_target, heₛ]
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw.2
    · intro hz
      have hzt := (hball hz).1
      exact ⟨e.symm z, ⟨e.map_target hzt, by simpa only [mem_preimage, e.right_inv hzt] using hz⟩,
        e.right_inv hzt⟩
  have hVsub : V ⊆ U := fun x hx => by
    have he := (hball hx.2).2
    change e.symm (e x) ∈ U at he
    rwa [e.left_inv hx.1] at he
  have hyV : y ∈ V := ⟨hy₀, mem_ball_self hr⟩
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  let L := (Homeomorph.addRight (-c)).trans (Homeomorph.mulLeft₀ (r : ℂ)⁻¹ (inv_ne_zero hrc))
  have hL (z : ℂ) : L z = (r : ℂ)⁻¹ * (z - c) := rfl
  have hLinv (z : ℂ) : L.symm z = (r : ℂ) * z + c := by
    apply L.injective
    rw [L.apply_symm_apply, hL, add_sub_cancel_right, ← mul_assoc, inv_mul_cancel₀ hrc, one_mul]
  have hLball (z : ℂ) : z ∈ ball c r ↔ L z ∈ ball 0 1 := by
    rw [mem_ball_zero_iff, hL, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le,
      inv_mul_eq_div, div_lt_one hr, mem_ball, dist_eq_norm]
  let b := e₀.trans L.toOpenPartialHomeomorph
  have hbs : b.source = V := by simp [b, heₛ]
  have hbt : b.target = ball 0 1 := by
    rw [OpenPartialHomeomorph.trans_target]
    ext z
    simp only [Homeomorph.toOpenPartialHomeomorph_target, univ_inter, mem_preimage, heₜ]
    change L.symm z ∈ ball c r ↔ z ∈ ball 0 1
    simpa only [L.apply_symm_apply] using hLball (L.symm z)
  have hby : b y = 0 := by
    change L (e y) = 0
    rw [hL, sub_self, mul_zero]
  have hAtlas : e₀ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Y :=
    restr_mem_maximalAtlas (contDiffGroupoid ω 𝓘(ℂ))
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) y) hV
  have hLf : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω L := by
    rw [contMDiff_iff_contDiff]
    rw [show (L : ℂ → ℂ) = _ from funext hL]
    fun_prop
  have hLi : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω L.symm := by
    rw [contMDiff_iff_contDiff]
    rw [show (L.symm : ℂ → ℂ) = _ from funext hLinv]
    fun_prop
  have hbhol : b ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Y := by
    apply b.mem_maximalAtlas_of_contMDiffOn
    · change ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (L ∘ e₀) b.source
      rw [hbs, ← heₛ]
      exact hLf.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas hAtlas)
    · change ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (e₀.symm ∘ L.symm) b.target
      apply (contMDiffOn_symm_of_mem_maximalAtlas hAtlas).comp hLi.contMDiffOn
      intro z hz
      rw [heₜ]
      exact (hLball (L.symm z)).2 (by rwa [L.apply_symm_apply, ← hbt])
  exact ⟨b, hbs.symm ▸ hyV, hbs.symm ▸ hVsub, hbt, hby, hbhol⟩

end Thurston
