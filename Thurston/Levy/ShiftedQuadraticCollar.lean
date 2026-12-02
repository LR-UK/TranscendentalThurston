module

public import Thurston.Levy.FiniteCapBoundaryRadii
public import Thurston.Levy.PuncturedQuadraticCollar
public import Thurston.Levy.BorderedQuadraticIndex
public import Thurston.Levy.RoundBoundaryWinding

@[expose] public section

/-! # Shift a collar past no zeros while avoiding the reference divisor -/

open Set Function Metric Topology LiZhongQC
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X]

/-- Move a positively parametrized collar slightly towards its
complementary region. The winding is unchanged and the reciprocal
circle avoids the reference divisor. -/
theorem exists_shifted_quadratic_collar
    {A : Finset X} {K : Set X} {γ : C(Circle, puncturedOpens A)}
    (P : HolomorphicCapBoundary (K := K) γ)
    (a : puncturedOpens A) {q : puncturedOpens A → ℂ → ℂ} (hq : IsHolQuadDiff q)
    (D : Divisor X)
    (hD : ∀ x, (D x : WithTop ℤ) =
      meromorphicOrderAt (extendPuncturedQD a q x) (chartAt ℂ x x))
    (u : C(Circle, {z : ℂ // z ≠ 0}))
    (hu : ∀ t, (u t : ℂ) = P.tangentValue q t)
    {l : ℝ} (hl : 0 < l) (hlr : l < P.radius)
    (hShell : {z : ℂ | l ≤ ‖z‖ ∧ ‖z‖ ≤ P.radius} ⊆ P.dom)
    {e : ℂ → Y} {U : Set ℂ} (he : InjOn e U) (E : Y →₀ ℤ) :
    ∃ r, l < r ∧ r < P.radius ∧
      (∀ z : ℂ, r ≤ ‖z‖ → ‖z‖ ≤ P.radius → D (P.chart z : X) = 0) ∧
      (∀ z ∈ U, ‖z‖ = l / r → E (e z) = 0) ∧
      ∃ u' : C(Circle, {z : ℂ // z ≠ 0}),
        nonzeroLoopDegree u' = nonzeroLoopDegree u ∧
        ∀ t : Circle, let z := (r : ℂ) * (t : ℂ)
          (u' t : ℂ) = pbQD q P.chart z z * (Complex.I * z) ^ 2 := by
  classical
  let f (z : ℂ) := pbQD q P.chart z z
  let g (z : ℂ) := f z * (Complex.I * z) ^ 2
  let h (z : ℂ) : X := P.chart z
  have hh (z : ℂ) (hz : z ∈ P.dom) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) h z :=
    ((contMDiff_subtype_val (n := 1) (U := puncturedOpens A) _).mdifferentiableAt one_ne_zero).comp
      z (P.holomorphic z hz)
  have hi : InjOn h P.dom := fun _ hx _ hy hEq => P.injective hx hy (Subtype.ext hEq)
  have hAnal (z : ℂ) (hz : z ∈ P.dom) : AnalyticAt ℂ f z :=
    (differentiableOn_pbQD_diagonal hq P.open_dom P.holomorphic).analyticAt
      (P.open_dom.mem_nhds hz)
  have hOrd (z : ℂ) (hz : z ∈ P.dom) :
      meromorphicOrderAt f z = (D (h z) : WithTop ℤ) := by
    have hMer : MeromorphicAt (extendPuncturedQD a q (h z)) (chartAt ℂ (h z) (h z)) :=
      extendPuncturedQD_analytic a hq (h z) ((chartAt ℂ (h z)).map_source (mem_chart_source _ _))
        (by rw [(chartAt ℂ (h z)).left_inv (mem_chart_source _ _)]; exact (P.chart z).2)
        |>.meromorphicAt
    have hE := pbQD_diagonal_meromorphicAt_and_order (extendPuncturedQD_isDiffFamily a q)
      P.open_dom hh hi hz hMer
    have heq : (fun w => pbQD (extendPuncturedQD a q) h w w) =ᶠ[𝓝[≠] z] f := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (P.open_dom.mem_nhds hz)] with w hw
      exact pbQD_diagonal_extendPuncturedQD a hq (P.holomorphic w hw)
    rw [← meromorphicOrderAt_congr heq, hE.2, ← hD]
  have hZero (z : ℂ) (hz : z ∈ P.dom) : D (h z) = 0 ↔ f z ≠ 0 := by
    rw [← WithTop.coe_eq_zero, ← hOrd z hz]
    exact (hAnal z hz).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff
  have hR : 0 < P.radius := hl.trans hlr
  have hRadial (z : ℂ) (hz : ‖z‖ = P.radius) : f z ≠ 0 := by
    let t : Circle := ⟨z / (P.radius : ℂ), mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, hz, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, div_self hR.ne'])⟩
    have ht : (P.radius : ℂ) * (t : ℂ) = z := by
      change (P.radius : ℂ) * (z / (P.radius : ℂ)) = z
      field_simp [Complex.ofReal_ne_zero.2 hR.ne']
    have hVal := hu t
    change (u t : ℂ) = g ((P.radius : ℂ) * (t : ℂ)) at hVal
    rw [ht] at hVal
    intro h'
    exact (u t).2 (hVal.trans (by simp [g, h']))
  let S₀ := P.dom ∩ h ⁻¹' (D.support : Set X)
  let T₀ := U ∩ e ⁻¹' (E.support : Set Y)
  have hS₀ : S₀.Finite := by
    have hFinite : (h '' S₀).Finite := D.support.finite_toSet.subset (by
      rintro _ ⟨z, hz, rfl⟩
      exact hz.2)
    exact hFinite.of_finite_image (hi.mono inter_subset_left)
  have hT₀ : T₀.Finite := by
    have hFinite : (e '' T₀).Finite := E.support.finite_toSet.subset (by
      rintro _ ⟨z, hz, rfl⟩
      exact hz.2)
    exact hFinite.of_finite_image (he.mono inter_subset_left)
  have hρ : P.radius ∉ (fun z : ℂ => ‖z‖) '' S₀ := by
    rintro ⟨z, hz, hzR⟩
    exact (Finsupp.mem_support_iff.1 hz.2) ((hZero z hz.1).2 (hRadial z hzR))
  obtain ⟨r, hrl, hrr, hS, hT⟩ := exists_shifted_reciprocal_radius hl hlr
    (hS₀.image fun z : ℂ => ‖z‖) (hT₀.image fun z : ℂ => ‖z‖) hρ
  have hStrip (z : ℂ) (hz₁ : r ≤ ‖z‖) (hz₂ : ‖z‖ ≤ P.radius) : D (h z) = 0 := by
    by_contra! hz
    exact Set.disjoint_left.1 hS ⟨hz₁, hz₂⟩
      ⟨z, ⟨hShell ⟨hrl.le.trans hz₁, hz₂⟩, Finsupp.mem_support_iff.2 hz⟩, rfl⟩
  have hRef (z : ℂ) (hz : z ∈ U) (hzr : ‖z‖ = l / r) : E (e z) = 0 := by
    by_contra! hE
    exact hT ⟨z, ⟨hz, Finsupp.mem_support_iff.2 hE⟩, hzr⟩
  refine ⟨r, hrl, hrr, hStrip, hRef, ?_⟩
  have hr := hl.trans hrl
  have hg (z : ℂ) (hz₁ : r ≤ ‖z‖) (hz₂ : ‖z‖ ≤ P.radius) : g z ≠ 0 := by
    exact mul_ne_zero ((hZero z (hShell ⟨hrl.le.trans hz₁, hz₂⟩)).1 (hStrip z hz₁ hz₂))
      (pow_ne_zero _ (mul_ne_zero Complex.I_ne_zero (norm_pos_iff.1 (hr.trans_le hz₁))))
  have hgC : ContinuousOn g {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ P.radius} := by
    intro z hz
    exact (((hAnal z (hShell ⟨hrl.le.trans hz.1, hz.2⟩)).continuousAt.mul
      ((continuous_const.mul continuous_id).pow 2).continuousAt)).continuousWithinAt
  let e' (t : Circle) := (r : ℂ) * (t : ℂ)
  have he' (t : Circle) : ‖e' t‖ = r := by
    rw [show e' t = (r : ℂ) * (t : ℂ) by rfl, norm_mul, Circle.norm_coe, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have hC' : Continuous (g ∘ e') :=
    continuousOn_univ.1 (hgC.comp (continuous_const.mul continuous_subtype_val).continuousOn
      fun t _ => by change r ≤ ‖e' t‖ ∧ ‖e' t‖ ≤ P.radius; rw [he' t]; exact ⟨le_rfl, hrr.le⟩)
  let u' : C(Circle, {z : ℂ // z ≠ 0}) :=
    ⟨fun t => ⟨g (e' t), hg _ ((he' t).symm ▸ le_rfl) ((he' t).symm ▸ hrr.le)⟩, hC'.subtype_mk _⟩
  exact ⟨u', nonzeroLoopDegree_eq_of_radial_displacement hr.le hrr.le g hgC hg (fun _ => rfl) hu,
    fun _ => rfl⟩

end Thurston
