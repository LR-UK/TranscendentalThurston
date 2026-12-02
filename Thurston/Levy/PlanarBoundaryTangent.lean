module

public import Thurston.Levy.CapWindingDegree
public import LiZhongQC.Lemmas.Umlaufsatz
public import TauCeti.Analysis.Contour.Winding.Number.Degree

@[expose] public section

/-! # Turning of a smooth positively oriented planar boundary -/

open Set Complex Topology LiZhongQC TauCeti unitInterval
open scoped Classical Interval

noncomputable section
namespace Thurston

private theorem smooth_planarCornerLoop
    {γ : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ) (hclosed : γ 0 = γ 1)
    (hderiv : ∀ t ∈ Icc (0 : ℝ) 1, deriv γ t ≠ 0)
    (hend : deriv γ 0 = deriv γ 1) (hinj : InjOn γ (Ico 0 1)) :
    b2_IsCornerLoop (fun _ : Fin 1 => γ) ∧
      derivWithin γ (Icc 0 1) 0 / derivWithin γ (Icc 0 1) 1 = 1 := by
  have hw (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : derivWithin γ (Icc 0 1) t = deriv γ t :=
    (hγ.differentiable one_ne_zero t).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hratio : derivWithin γ (Icc 0 1) 0 / derivWithin γ (Icc 0 1) 1 = 1 := by
    rw [hw _ h0, hw _ h1, hend, div_self (hderiv 1 h1)]
  refine ⟨⟨fun _ => hγ.contDiffOn, fun _ t ht => ?_, fun _ => hclosed.symm,
    fun i j s hs t ht he => ⟨Subsingleton.elim i j, hinj hs ht he⟩, fun _ => ?_⟩, hratio⟩
  · rw [hw _ ht]; exact hderiv t ht
  · simpa only [hratio] using (one_mem_slitPlane : (1 : ℂ) ∈ slitPlane)

/-- A regular positively oriented Jordan boundary has tangent
loop of degree one in the ambient planar frame. -/
theorem nonzeroLoopDegree_eq_one_of_positive_planar_tangent
    {γ : ℝ → ℂ} {D : Set ℂ} (hγ : ContDiff ℝ 1 γ) (hclosed : γ 0 = γ 1)
    (hderiv : ∀ t ∈ Icc (0 : ℝ) 1, deriv γ t ≠ 0)
    (hend : deriv γ 0 = deriv γ 1) (hinj : InjOn γ (Ico 0 1))
    (hD : b2_IsPosBoundary (fun _ : Fin 1 => γ) D)
    (v : C(Circle, {z : ℂ // z ≠ 0}))
    (hv : ∀ t : I, (v (Circle.expLoop t) : ℂ) = deriv γ t) :
    nonzeroLoopDegree v = 1 := by
  obtain ⟨hC, hratio⟩ := smooth_planarCornerLoop hγ hclosed hderiv hend hinj
  let p := Circle.expLoop.map (nonzeroLoopDirection v).continuous
  obtain ⟨θ, hθ⟩ := Circle.exists_lift p
  let ψ (t : ℝ) := θ (projIcc 0 1 zero_le_one t)
  have hψval (t : I) : ψ t = θ t := by
    exact congrArg θ (projIcc_of_mem zero_le_one t.2)
  have hψ : b2_IsAngleFn (deriv γ) 0 1 ψ := by
    refine ⟨(θ.continuous.comp continuous_projIcc).continuousOn, ?_⟩
    intro t ht
    let u : I := ⟨t, Ioo_subset_Icc_self ht⟩
    have h := congrArg (fun z : Circle => (z : ℂ)) (hθ u)
    change (Circle.exp (θ u) : ℂ) = (nonzeroLoopDirection v (Circle.expLoop u) : ℂ) at h
    rw [Circle.coe_exp, coe_nonzeroLoopDirection, hv u] at h
    have hn : (‖deriv γ t‖ : ℂ) ≠ 0 := ofReal_ne_zero.2
      (norm_ne_zero_iff.2 (hderiv t u.2))
    rw [← hψval u] at h
    exact (div_eq_iff hn).1 h.symm |>.trans (mul_comm _ _)
  have hturn := b2_umlaufsatz hC hD (ψ := fun _ => ψ) (fun _ => hψ)
  have hangle (k : Fin 1) : b2_extAngle (fun _ : Fin 1 => γ) k = 0 := by
    unfold b2_extAngle
    rw [hratio, arg_one]
  simp only [hangle, Finset.sum_const_zero, sub_zero, Fin.sum_univ_one] at hturn
  change ψ ((1 : I) : ℝ) - ψ ((0 : I) : ℝ) = 2 * Real.pi at hturn
  rw [hψval 1, hψval 0] at hturn
  exact Circle.degree_eq_of_sub_eq p θ.continuous hθ (by simpa using hturn)

/-- The positive Jordan boundary winds once about its inside and
zero times about its outside. -/
theorem windingNumber_eq_ite_of_positive_planarBoundary
    {γ : ℝ → ℂ} {D : Set ℂ} (hγ : ContDiff ℝ 1 γ) (hclosed : γ 0 = γ 1)
    (hderiv : ∀ t ∈ Icc (0 : ℝ) 1, deriv γ t ≠ 0)
    (hend : deriv γ 0 = deriv γ 1) (hinj : InjOn γ (Ico 0 1))
    (hD : b2_IsPosBoundary (fun _ : Fin 1 => γ) D)
    {w : ℂ} (hw : w ∉ frontier D) :
    Contour.windingNumber γ 0 1 w = if w ∈ D then 1 else 0 := by
  obtain ⟨hC, -⟩ := smooth_planarCornerLoop hγ hclosed hderiv hend hinj
  have hfr := hD.2.2.2.2.1
  have hne (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : γ t ≠ w := fun he =>
    hw (hfr.symm ▸ mem_iUnion.2 ⟨(0 : Fin 1), t, ht, he⟩)
  let Γ : Path (γ 0) (γ 0) :=
    { toFun := fun t => γ t
      continuous_toFun := hγ.continuous.comp continuous_subtype_val
      source' := rfl
      target' := hclosed.symm }
  let a (t : I) : ℂ := Γ t - w
  have ha : Continuous a := Γ.continuous.sub continuous_const
  have ha₀ (t : I) : a t ≠ 0 := sub_ne_zero.2 (hne t t.2)
  let v := normalizeToSphere a ha ha₀
  have hv (t : I) : (v t : ℂ) = a t / ‖a t‖ := by
    rw [show (v t : ℂ) = NormedSpace.normalize (a t) from coe_normalizeToSphere_apply _ _ _ _,
      NormedSpace.normalize, Complex.real_smul, Complex.ofReal_inv, inv_mul_eq_div]
  have hv10 : v 1 = v 0 := by
    apply Subtype.ext
    rw [hv, hv]
    simp only [a, Path.target, Path.source]
  let V : Path (v 0) (v 0) :=
    { toFun := v
      continuous_toFun := v.continuous
      source' := rfl
      target' := hv10 }
  have hE : EqOn Γ.extend γ (Icc 0 1) := fun _ ht => Path.extend_apply Γ ht
  have hC1 : IsPiecewiseC1On Γ.extend 0 1 :=
    (IsPiecewiseC1On.of_contDiffOn hγ.contDiffOn).congr
      (by simpa only [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hE)
  have hWind := Contour.windingNumber_eq_degree_of_eq_div_norm Γ V hC1
    (fun t => hne t t.2) hv
  rw [Contour.windingNumber_congr_curve (hE.mono (by
    rw [uIoo_of_le zero_le_one]; exact Ioo_subset_Icc_self))] at hWind
  have hsub : ContinuousOn (fun t => γ t - w) (Icc 0 1) :=
    hγ.continuous.continuousOn.sub continuousOn_const
  obtain ⟨θ, hθ⟩ := b2_exists_angleFn (f := fun t => γ t - w) zero_le_one hsub
    (fun t ht => sub_ne_zero.2 (hne t ht)) (fun _ _ => ⟨1, one_pos, by simp⟩)
  have hexp (t : I) : Circle.exp (θ t) = V t := by
    apply Circle.ext
    change (Circle.exp (θ t) : ℂ) = (v t : ℂ)
    rw [Circle.coe_exp, hv, eq_div_iff (ofReal_ne_zero.2 (norm_ne_zero_iff.2 (ha₀ t))), mul_comm]
    exact (b2_angleFn_eq_Icc zero_lt_one hsub hθ t t.2).symm
  have hchange := Circle.sub_eq_degree_mul V hθ.1.domRestrict hexp
  change θ 1 - θ 0 = _ at hchange
  rw [hWind]
  split_ifs with h
  · have hturn := b2_wind_in hC hD h (L := fun _ => θ) (fun _ => hθ)
    simp only [Fin.sum_univ_one] at hturn
    have hd : Circle.degree V = 1 := by
      rw [hturn] at hchange
      exact_mod_cast (show (Circle.degree V : ℝ) = 1 by nlinarith [Real.pi_pos])
    rw [hd, Int.cast_one]
  · have hext : w ∉ closure D := fun hm => hw (by rw [hD.1.frontier_eq]; exact ⟨hm, h⟩)
    have hturn := b2_wind_out hC hD hext (L := fun _ => θ) (fun _ => hθ)
    simp only [Fin.sum_univ_one] at hturn
    have hd : Circle.degree V = 0 := by
      rw [hturn] at hchange
      exact_mod_cast (show (Circle.degree V : ℝ) = 0 by nlinarith [Real.pi_pos])
    rw [hd, Int.cast_zero]

end Thurston
