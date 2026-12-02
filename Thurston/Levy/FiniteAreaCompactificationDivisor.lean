module

public import Thurston.Levy.PuncturedDifferentialExtension
public import Thurston.Obstruction.AdmissibleSpherePoles
public import Thurston.Cylinder.VIdentity
public import Mathlib.Analysis.Meromorphic.NormalForm

@[expose] public section

/-! # Divisors of finite-area differentials on a compactification -/

open Set Filter Function Topology MeasureTheory LiZhongQC
open scoped ContDiff Manifold ENNReal
noncomputable section
namespace Thurston

/-- Nonzero quadratic differentials have a nonzero coefficient in
the preferred chart at some point. -/
theorem exists_nonzero_centred_coefficient
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {q : X → ℂ → ℂ}
    (hq : IsDiffFamily 2 0 q) (hn : q ≠ 0) :
    ∃ x, q x (chartAt ℂ x x) ≠ 0 := by
  by_contra! h
  apply hn
  funext a z
  by_cases hz : z ∈ (chartAt ℂ a).target
  · let x := (chartAt ℂ a).symm z
    have he := hq.2 x a z hz (mem_chart_source ℂ x)
    have hT : chartTransition x a z = chartAt ℂ x x := rfl
    simpa [hT, h x] using he
  · exact hq.1 a z hz

/-- Extending through the inverse of the open inclusion preserves
nonvanishing at each regular point. -/
theorem extendPuncturedQD_nonzero_at_regular_point
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    {U : TopologicalSpace.Opens X} (x₀ : U) {q : U → ℂ → ℂ} {x : U}
    (hx : q x (chartAt ℂ x x) ≠ 0) :
    extendPuncturedQD x₀ q x (chartAt ℂ (x : X) x) ≠ 0 := by
  let a : X := x
  let e := chartAt ℂ a
  let z := e a
  let J := openInclusionInverse U x₀
  let g : ℂ → ℂ := fun w => chartAt ℂ x (J (e.symm w))
  have hz : z ∈ e.target := e.map_source (mem_chart_source ℂ a)
  have he : e.symm z = a := e.left_inv (mem_chart_source ℂ a)
  have hJ : J (e.symm z) = x := by
    apply Subtype.ext
    rw [he]
    exact openInclusionInverse_val x₀ x.2
  have hW : ∀ᶠ w in 𝓝 z, w ∈ e.target ∧ e.symm w ∈ U := by
    exact (e.isOpen_inter_preimage_symm U.isOpen).mem_nhds ⟨hz, show e.symm z ∈ U by rw [he]; exact x.2⟩
  have hb : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e.symm z :=
    mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ a) hz
  have hJd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (J ∘ e.symm) z :=
    (openInclusionInverse_holomorphic x₀ (he.symm ▸ x.2)).comp z hb
  have hsrc : J (e.symm z) ∈ (chartAt ℂ x).source := hJ.symm ▸ mem_chart_source ℂ x
  have hv : ∀ᶠ w in 𝓝 z, J (e.symm w) ∈ (chartAt ℂ x).source :=
    hJd.continuousAt.eventually ((chartAt ℂ x).open_source.mem_nhds hsrc)
  have hinj : ∃ D ∈ 𝓝 z, InjOn g D := by
    refine ⟨{w | (w ∈ e.target ∧ e.symm w ∈ U) ∧ J (e.symm w) ∈ (chartAt ℂ x).source},
      hW.and hv, ?_⟩
    intro w hw w' hw' h
    have hh := congrArg Subtype.val ((chartAt ℂ x).injOn hw.2 hw'.2 h)
    change (J (e.symm w) : X) = (J (e.symm w') : X) at hh
    rw [openInclusionInverse_val x₀ hw.1.2, openInclusionInverse_val x₀ hw'.1.2] at hh
    exact e.symm.injOn hw.1.1 hw'.1.1 hh
  have hg : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ g w := by
    filter_upwards [hW, hv] with w hw hs
    have hb' : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e.symm w :=
      mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ a) hw.1
    have hJd' := (openInclusionInverse_holomorphic x₀ hw.2).comp w hb'
    exact mdifferentiableAt_iff_differentiableAt.1
      ((mdifferentiableAt_atlas (chart_mem_atlas ℂ x) hs).comp w hJd')
  have hd : deriv g z ≠ 0 := (hasStrictDerivAt_deriv_ne_zero_of_injOn hg hinj).2
  change extendPuncturedQD x₀ q a z ≠ 0
  have hEq : extendPuncturedQD x₀ q a z = q x (chartAt ℂ x x) * deriv g z ^ 2 := by
    have hreg : e.symm z ∈ U := he.symm ▸ x.2
    have h : extendPuncturedQD x₀ q a z = liftQD q J a z := by
      simp [extendPuncturedQD, hz, hreg, e, J]
    rw [h]
    unfold liftQD
    change q (J (e.symm z)) (chartAt ℂ (J (e.symm z)) (J (e.symm z))) *
      deriv (fun w => chartAt ℂ (J (e.symm z)) (J (e.symm w))) z ^ 2 = _
    rw [hJ]
  rw [hEq]
  exact mul_ne_zero hx (pow_ne_zero 2 hd)

/-- A nonzero finite-area holomorphic quadratic differential on the
complement of a finite marked set has a divisor on the filled
surface, with at most simple marked poles and the genus zero bound. -/
theorem exists_divisor_of_finite_area_differential
    {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [SecondCountableTopology X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    {g : ℕ} (hX : HasGenus X g) (A : Finset X)
    {U : TopologicalSpace.Opens X} (x₀ : U) [MeasurableSpace U] [BorelSpace U]
    (hU : (U : Set X) = (A : Set X)ᶜ)
    {q : U → ℂ → ℂ} (hq : IsHolQuadDiff q) (hfin : quadDiffNorm q ≠ ⊤) (hn : q ≠ 0) :
    ∃ Q : LiZhongQC.Divisor X,
      (∀ x, (Q x : WithTop ℤ) = meromorphicOrderAt (extendPuncturedQD x₀ q x) (chartAt ℂ x x)) ∧
      (∑ x ∈ Q.support, max (Q x) 0) ≤ 4 * (g : ℤ) - 4 + (A.card : ℤ) := by
  let e := extendPuncturedQD x₀ q
  have hUfin : (U : Set X)ᶜ.Finite := by rw [hU, compl_compl]; exact A.finite_toSet
  have hO := extendPuncturedQD_orders x₀ hUfin hq hfin
  have he := extendPuncturedQD_isDiffFamily x₀ q
  have hm (x : X) : MeromorphicAt (e x) (chartAt ℂ x x) := (hO x).1
  obtain ⟨x, hx⟩ := exists_nonzero_centred_coefficient hq.1 hn
  have hz := (chartAt ℂ (x : X)).map_source (mem_chart_source ℂ (x : X))
  have hv : (chartAt ℂ (x : X)).symm (chartAt ℂ (x : X) x) ∈ U := by
    rw [(chartAt ℂ (x : X)).left_inv (mem_chart_source ℂ (x : X))]
    exact x.2
  have hA := extendPuncturedQD_analytic x₀ hq (x : X) hz hv
  have hzero : meromorphicOrderAt (e x) (chartAt ℂ (x : X) x) = 0 :=
    hA.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.2 (extendPuncturedQD_nonzero_at_regular_point x₀ hx)
  have hne : ∃ y : X, meromorphicOrderAt (e y) (chartAt ℂ y y) ≠ ⊤ :=
    ⟨x, by rw [hzero]; exact WithTop.zero_ne_top⟩
  apply exists_quadDivisor_positive_order_le hX he hm (quadratic_order_ne_top_of_exists hX he hm hne) A
    ?_ (fun y => (hO y).2.1)
  intro y hy
  apply (hO y).2.2
  rwa [show y ∈ U ↔ y ∈ (U : Set X) from Iff.rfl, hU]

end Thurston
