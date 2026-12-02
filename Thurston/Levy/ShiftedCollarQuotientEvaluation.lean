module

public import Thurston.Levy.QuadraticQuotientCoordinate
public import Thurston.Levy.ReciprocalCapTangentEvaluation

@[expose] public section

/-! # A quadratic coefficient, reference and quotient on one shifted collar -/

open Set Function Filter Metric Topology Jacobians LiZhongQC
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

/-- A positively parametrized original collar tangent value is the
product of the normalized reference tangent and the scalar quotient
on the cap, both evaluated with the reversed circle parameter. -/
theorem shifted_collar_tangent_eq_reference_mul_quotient
    {V : Type*} [TopologicalSpace V] [T2Space V] [ChartedSpace ℂ V]
    [IsManifold 𝓘(ℂ) ω V]
    {q p : V → ℂ → ℂ} {Q : MeromorphicFunction V}
    (hQ : Q.toFun = fun x => q x (chartAt ℂ x x) / p x (chartAt ℂ x x))
    {b : ℂ → V} {U : Set ℂ} (hU : IsOpen U)
    (hb : ∀ w ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) b w) (hbi : InjOn b U)
    {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (t : Circle)
    {f ref : ℂ → ℂ} {R : Set ℂ}
    (hR : IsOpen R) (hRef : MeromorphicOn ref R)
    (hz : ((r : ℂ) * (t : ℂ)) ∈ U)
    (hRz : (((a / r : ℝ) : ℂ) * ((t⁻¹ : Circle) : ℂ)) ∈ R)
    (hQz : Q.orderW (b ((r : ℂ) * (t : ℂ))) = 0)
    (hRefZ : meromorphicOrderAt ref (((a / r : ℝ) : ℂ) * ((t⁻¹ : Circle) : ℂ)) = 0)
    (hf : ContinuousAt f ((r : ℂ) * (t : ℂ)))
    (hCoeff : ∀ z ∈ U, f z = pbQD q b z z)
    (hRefCoeff : ∀ z ∈ U, pbQD p b z z =
      ref ((a : ℂ) / z) * deriv (fun w : ℂ => (a : ℂ) / w) z ^ 2) :
    let z := (r : ℂ) * (t : ℂ)
    let w := ((a / r : ℝ) : ℂ) * ((t⁻¹ : Circle) : ℂ)
    f z * (Complex.I * z) ^ 2 =
      Q.holoRepr (b z) * (toMeromorphicNFOn ref R w * (Complex.I * w) ^ 2) := by
  intro z w
  let τ (y : ℂ) := (a : ℂ) / y
  have hz₀ : z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero t)
  have hw : τ z = w := by
    dsimp [τ, z, w]
    rw [Complex.ofReal_div]
    field_simp [Complex.ofReal_ne_zero.2 hr.ne', Circle.coe_ne_zero t]
  have hbNE : Tendsto b (𝓝[≠] z) (𝓝[≠] (b z)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact (hb z hz).continuousAt.continuousWithinAt
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hz)] with y hy hyU
      exact fun he => hy (hbi hyU hz he)
  have hRefN := tendsto_normalized_meromorphic_germ (hRef w hRz) hRefZ.ge
  have hNF : toMeromorphicNFAt ref w w ≠ 0 :=
    (hRef w hRz).meromorphicOrderAt_eq_zero_iff_toMeromorphicNFAt_ne_zero.1 hRefZ
  have hInv := tendsto_reciprocal_coordinate_nhdsNE (Complex.ofReal_ne_zero.2 ha.ne') hz₀
  rw [show ((a : ℂ) / z) = w from hw] at hInv
  have hNE : ∀ᶠ y in 𝓝[≠] z, ref ((a : ℂ) / y) ≠ 0 :=
    (hRefN.comp hInv) (isOpen_ne.mem_nhds hNF)
  have hDer : ∀ᶠ y : ℂ in 𝓝[≠] z, y ≠ 0 :=
    mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds hz₀)
  have hEq : ∀ᶠ y in 𝓝[≠] z,
      f y = Q.toFun (b y) * ref ((a : ℂ) / y) * ((-(a : ℂ)) / y ^ 2) ^ 2 := by
    filter_upwards [hNE, hDer, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hz)] with y hN hy₀ hy
    have hd := deriv_reciprocal_coordinate (a : ℂ) hy₀
    have hp := hRefCoeff y hy
    rw [hd] at hp
    have hNonZero : pbQD p b y y ≠ 0 := by
      rw [hp]
      exact mul_ne_zero hN (pow_ne_zero _ (div_ne_zero
        (neg_ne_zero.2 (Complex.ofReal_ne_zero.2 ha.ne')) (pow_ne_zero _ hy₀)))
    rw [mul_assoc, ← hp,
      meromorphic_quadratic_quotient_comp_coordinate hQ hU hb hbi hy,
      div_mul_cancel₀ _ hNonZero, hCoeff y hy]
  rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hRef (show w ∈ R from hRz)]
  exact reciprocal_cap_tangent_value_eq_mul ha hr t
    ((tendsto_meromorphicFunction_holoRepr_of_order_nonneg Q (b z) hQz.ge).comp hbNE)
    hRefN hf hEq

end Thurston
