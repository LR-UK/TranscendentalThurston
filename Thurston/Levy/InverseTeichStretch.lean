module

public import Thurston.Analysis.PuncturedRayRegular
public import Thurston.Cylinder.TeichStretch

@[expose] public section

/-! # The exact inverse Teichmüller stretch -/

open Set Complex Filter Topology LiZhongQC
open scoped Manifold ContDiff

noncomputable section
namespace Thurston

theorem isNaturalParameterAt_const_mul {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {q : X → ℂ → ℂ} {x : X} {ζ : ℂ → ℂ} (h : IsNaturalParameterAt q x ζ)
    {c : ℂ} (hc : c ≠ 0) :
    IsNaturalParameterAt (c ^ 2 • q) x (fun z => c * ζ z) := by
  obtain ⟨ha, h₀, hd, hev⟩ := h
  refine ⟨analyticAt_const.mul ha, by simp [h₀], ?_, ?_⟩
  · rw [deriv_const_mul_field']
    exact mul_ne_zero hc hd
  · filter_upwards [hev] with z hz
    rw [deriv_const_mul_field', mul_pow, hz]
    rfl

/-- A quarter turn interchanges the expanding and contracting axes. -/
theorem teichStretch_I_teichStretch {k : ℝ} (hk : k < 1) (z : ℂ) :
    teichStretch k (I * teichStretch k z) = (↑((1 + k) / (1 - k)) * I) * z := by
  apply Complex.ext <;>
    simp only [teichStretch_re hk, teichStretch_im hk, Complex.mul_re, Complex.mul_im,
      I_re, I_im, ofReal_re, ofReal_im] <;> ring

/-- The inverse has the same dilatation parameter. Its initial differential
is rotated by a half turn, and its terminal differential also carries
the square of the forward stretch factor. -/
theorem IsTeichmullerMap.inverse_rotated
    {X Y : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X] [Nonempty X]
    [ChartedSpace ℂ X] [TopologicalSpace Y] [ChartedSpace ℂ Y]
    {f : X ≃ₜ Y} {q : X → ℂ → ℂ} {r : Y → ℂ → ℂ} {k : ℝ}
    (h : IsTeichmullerMap f q r k) :
    let K : ℝ := (1 + k) / (1 - k)
    IsTeichmullerMap f.symm (I ^ 2 • r) (((K : ℂ) * I) ^ 2 • q) k := by
  intro K
  have hI : I ≠ 0 := Complex.I_ne_zero
  have hK : (K : ℂ) * I ≠ 0 := by
    apply mul_ne_zero _ hI
    exact Complex.ofReal_ne_zero.2 (div_pos (by linarith [h.k_nonneg]) (sub_pos.2 h.k_lt_one)).ne'
  have hr : r ≠ 0 := by
    obtain ⟨x, hx⟩ := (s26u_frequently_regular h.initial h.initial_ne (Classical.arbitrary X)).exists
    have hy := (h.regular x hx).1
    intro hz
    exact hy (by simp [hz])
  have hr' : I ^ 2 • r ≠ 0 := smul_ne_zero (pow_ne_zero 2 hI) hr
  refine ⟨s28q_isQCRS_symm h.qc, (holQuadDiffSubmodule _).smul_mem _ h.terminal, hr',
    (holQuadDiffSubmodule _).smul_mem _ h.initial, h.k_nonneg, h.k_lt_one, ?_, ?_⟩
  · intro y
    obtain ⟨x, rfl⟩ := f.surjective y
    intro hy
    have hyr := (s26_isRegularPoint_smul (pow_ne_zero 2 hI) (f x)).1 hy
    have hxr := (isRegularPoint_teichmuller_iff h x).1 hyr
    obtain ⟨-, ζ, ξ, hζ, hξ, hEquation⟩ := h.regular x hxr
    have hxq := (s26_isRegularPoint_smul (pow_ne_zero 2 hK) x).2 hxr
    rw [f.symm_apply_apply]
    refine ⟨hxq, fun z => I * ξ z, fun z => (K : ℂ) * I * ζ z,
      isNaturalParameterAt_const_mul hξ hI, isNaturalParameterAt_const_mul hζ hK, ?_⟩
    let e := chartAt ℂ x
    let d := chartAt ℂ (f x)
    let J (w : ℂ) := e (f.symm (d.symm w))
    have hdx : (f x) ∈ d.source := mem_chart_source ℂ (f x)
    have hx : x ∈ e.source := mem_chart_source ℂ x
    have hxBack : f.symm (d.symm (d (f x))) = x := by rw [d.left_inv hdx, f.symm_apply_apply]
    have hdCont : ContinuousAt d.symm (d (f x)) := d.symm.continuousAt (d.map_source hdx)
    have hBack : ContinuousAt (fun w => f.symm (d.symm w)) (d (f x)) :=
      f.symm.continuous.continuousAt.comp hdCont
    have hJ : Tendsto J (𝓝 (d (f x))) (𝓝 (e x)) := by
      have hc := ContinuousAt.comp_of_eq (e.continuousAt hx) hBack hxBack
      simpa only [Function.comp_def, hxBack] using hc.tendsto
    have hE : ∀ᶠ w in 𝓝 (d (f x)), f.symm (d.symm w) ∈ e.source := by
      have hEv : ∀ᶠ y in 𝓝 x, y ∈ e.source := e.open_source.mem_nhds hx
      exact hBack.tendsto.eventually (hxBack.symm ▸ hEv)
    have hD : ∀ᶠ w in 𝓝 (d (f x)), w ∈ d.target := d.open_target.mem_nhds (d.map_source hdx)
    filter_upwards [hJ.eventually hEquation, hE, hD] with w hw hwE hwD
    have hBackExpr : localMapExpr f x (J w) = w := by
      change d (f (e.symm (e (f.symm (d.symm w))))) = w
      rw [e.left_inv hwE, f.apply_symm_apply, d.right_inv hwD]
    rw [hBackExpr] at hw
    have hJExpr : localMapExpr f.symm (f x) w = J w := by
      unfold localMapExpr J e d
      rw [f.symm_apply_apply]
    change (K : ℂ) * I * ζ (localMapExpr f.symm (f x) w) = teichStretch k (I * ξ w)
    rw [hJExpr, hw, teichStretch_I_teichStretch h.k_lt_one]
  · intro y n hyn
    obtain ⟨x, rfl⟩ := f.surjective y
    rw [f.symm_apply_apply]
    have hy := (s26_isZeroOfOrder_smul (pow_ne_zero 2 hI) (f x) n).1 hyn
    obtain ⟨m, ζ, Z, hZ⟩ := s26d_a_data_exists h.initial h.initial_ne x
    have hm := h.zero x m hZ.order
    have he : m = n := by
      unfold IsZeroOfOrder at hm hy
      exact_mod_cast hm.symm.trans hy
    exact (s26_isZeroOfOrder_smul (pow_ne_zero 2 hK) x n).2 (he ▸ hZ.order)

end Thurston
