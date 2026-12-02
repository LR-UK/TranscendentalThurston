module

public import Thurston.Foliation.Basic
public import Thurston.Donor.ELC.PuncturedDisc
public import Thurston.MS.LocalInverse

@[expose] public section

/-! # Punctured holomorphic coordinate discs at the marks -/

open Set Filter Metric Topology SurfaceDynamics.BKL
open LiZhongQC
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] {A : Finset X}

/-- A mark has a neighbourhood whose intersection with the punctured surface
has the holomorphic coordinate of a punctured unit disc. -/
theorem exists_marked_punctured_chart {a : X} (ha : a ∈ A) :
    ∃ (U : Set X) (W : Set (puncturedOpens A)), U ∈ 𝓝 a ∧ IsOpen W ∧
      (∀ x : puncturedOpens A, (x : X) ∈ U → x ∈ W) ∧
      ∃ (κh : W ≃ₜ puncturedUnitDisc) (κ : puncturedOpens A → ℂ),
        (∀ x : W, κ x = κh x) ∧
        ∀ x ∈ W, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) κ x := by
  let e := chartAt ℂ a
  have haS : a ∈ e.source := mem_chart_source ℂ a
  have haT : e a ∈ e.target := e.map_source haS
  let K : Set X := ((A : Set X) \ {a})ᶜ
  have hK : IsOpen K := ((A.finite_toSet.subset sdiff_subset).isClosed).isOpen_compl
  have haK : a ∈ K := fun h => h.2 rfl
  have hNK : e.symm ⁻¹' K ∈ 𝓝 (e a) := (e.continuousAt_symm haT).preimage_mem_nhds
    (by rw [e.left_inv haS]; exact hK.mem_nhds haK)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (e.open_target.mem_nhds haT) hNK)
  let U := e.source ∩ e ⁻¹' ball (e a) r
  have hU : IsOpen U := e.isOpen_inter_preimage isOpen_ball
  have haU : a ∈ U := ⟨haS, mem_ball_self hr⟩
  let W : Set (puncturedOpens A) := Subtype.val ⁻¹' U
  have hW : IsOpen W := hU.preimage continuous_subtype_val
  let κ : puncturedOpens A → ℂ := fun x => (e x - e a) / (r : ℂ)
  have hrne : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hκ (x : W) : κ x ∈ puncturedUnitDisc := by
    have hx : (x.1 : X) ∈ U := x.2
    refine ⟨mem_ball_zero_iff.2 ?_, ?_⟩
    · have hdist : ‖e (x.1 : X) - e a‖ < r := by
        rw [← dist_eq_norm]
        exact Metric.mem_ball.1 (show e (x.1 : X) ∈ ball (e a) r from hx.2)
      change ‖(e (x.1 : X) - e a) / (r : ℂ)‖ < 1
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_lt_one hr]
      exact hdist
    · intro h
      have heq : κ x = 0 := h
      have hxa : (x.1 : X) = a := e.injOn hx.1 haS
        (sub_eq_zero.1 ((div_eq_zero_iff.1 heq).resolve_right hrne))
      exact x.1.2 (hxa.symm ▸ ha)
  let l : ℂ → ℂ := fun z => e a + (r : ℂ) * z
  have hl (z : puncturedUnitDisc) : l z ∈ ball (e a) r := by
    rw [mem_ball, dist_eq_norm, show l z - e a = (r : ℂ) * z by dsimp [l]; ring,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.1 z.2.1)
  have hlT (z : puncturedUnitDisc) : l z ∈ e.target := (hball (hl z)).1
  have hlK (z : puncturedUnitDisc) : e.symm (l z) ∉ A := by
    intro hm
    have hKa : e.symm (l z) = a := by
      by_contra h
      exact (hball (hl z)).2 ⟨hm, h⟩
    have heq : l z = e a := (e.right_inv (hlT z)).symm.trans (congrArg e hKa)
    have hmul : (r : ℂ) * z = 0 := by
      dsimp [l] at heq
      linear_combination heq
    exact z.2.2 ((mul_eq_zero.1 hmul).resolve_left hrne)
  let g : puncturedUnitDisc → W := fun z =>
    ⟨⟨e.symm (l z), hlK z⟩, e.map_target (hlT z), by
      change e (e.symm (l z)) ∈ ball (e a) r
      rw [e.right_inv (hlT z)]
      exact hl z⟩
  have hlc : Continuous (fun z : puncturedUnitDisc => l z) :=
    continuous_const.add (continuous_const.mul continuous_subtype_val)
  have hgc : Continuous g :=
    (e.continuousOn_symm.comp_continuous hlc hlT).subtype_mk _ |>.subtype_mk _
  have hκc : Continuous (fun x : W => κ x) := by
    have he : Continuous (fun x : W => e (x.1 : X)) :=
      e.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
        (fun x => x.2.1)
    exact (he.sub continuous_const).div_const _
  let κh : W ≃ₜ puncturedUnitDisc := {
    toFun x := ⟨κ x, hκ x⟩
    invFun := g
    left_inv := by
      intro x
      apply Subtype.ext
      apply Subtype.ext
      have heq : l (κ x) = e (x.1 : X) := by
        dsimp [l, κ]
        field_simp
        ring
      change e.symm (l (κ x)) = (x.1 : X)
      rw [heq, e.left_inv x.2.1]
    right_inv := by
      intro z
      apply Subtype.ext
      change (e (e.symm (l z)) - e a) / (r : ℂ) = z
      rw [e.right_inv (hlT z)]
      dsimp [l]
      field_simp
      ring
    continuous_toFun := hκc.subtype_mk _
    continuous_invFun := hgc }
  refine ⟨U, W, hU.mem_nhds haU, hW, fun _ h => h, κh, κ, fun _ => rfl, ?_⟩
  intro x hx
  have hx' : (x : X) ∈ U := hx
  have hxS : (x : X) ∈ (chartAt ℂ a).source := hx'.1
  have hval : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun y : puncturedOpens A => (y : X)) x :=
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  have he := (mdifferentiableAt_atlas (chart_mem_atlas ℂ a) hxS).comp x hval
  have hlin : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z : ℂ => (z - e a) / (r : ℂ)) (e x) :=
    mdifferentiableAt_iff_differentiableAt.2 (by fun_prop)
  exact hlin.comp x he

end Thurston
