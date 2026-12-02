module

public import Thurston.Levy.LimitingCoverChartProjection
public import Thurston.Levy.FiniteAreaCover
public import TauCeti.Topology.Covering.Countable

@[expose] public section

/-! # Finite degree from the aligned preferred chart of a limiting cover -/

open Set Filter Function Topology MeasureTheory LiZhongQC TauCeti TauCeti.UniversalCover
open scoped ContDiff Manifold
noncomputable section
namespace Thurston

variable {B : Type*} [TopologicalSpace B] [T2Space B] [PathConnectedSpace B]
  [LocallyPathConnectedSpace B] [SemilocallySimplyConnectedSpace B] [SecondCountableTopology B]
  [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ω B]
  {b : B} {H : Subgroup (FundamentalGroup B b)}

/-- The local expression of the limiting projection in its
preferred pulled-back coordinates is the identity. -/
theorem pbQD_limitingCover_eq_base
    (q : B → ℂ → ℂ) (a : SubgroupQuotient b H) {z : ℂ}
    (hz : z ∈ (chartAt ℂ a).target)
    (hzb : z ∈ (chartAt ℂ (subgroupQuotientProj b H a)).target) :
    pbQD q (subgroupQuotientProj b H) a z = q (subgroupQuotientProj b H a) z := by
  let G := subgroupQuotientProj b H
  have hId : pbLocal G a =ᶠ[𝓝 z] id := by
    filter_upwards [(chartAt ℂ a).open_target.mem_nhds hz,
      (chartAt ℂ (G a)).open_target.mem_nhds hzb] with w hw hw'
    unfold pbLocal
    change chartAt ℂ (G a) (G ((chartAt ℂ a).symm w)) = w
    have he : G ((chartAt ℂ a).symm w) = (chartAt ℂ (G a)).symm w :=
      chartAt_limitingCover_symm_project a hw
    rw [he, (chartAt ℂ (G a)).right_inv hw']
  change q (G a) (pbLocal G a z) * deriv (pbLocal G a) z ^ 2 = q (G a) z
  rw [hId.self_of_nhds, hId.deriv_eq, deriv_id, id_eq, one_pow, mul_one]

/-- A positive scale in the based preferred chart determines the
differential on the entire connected cover. Finite area then makes
every fibre finite. -/
theorem finite_limitingCover_of_aligned_preferred_coefficients
    {q : B → ℂ → ℂ} (hq : IsHolQuadDiff q) (hqn : q ≠ 0)
    {R : SubgroupQuotient b H → ℂ → ℂ} (hR : IsHolQuadDiff R) (hfin : quadDiffNorm R ≠ ⊤)
    (a : SubgroupQuotient b H) {c : ℝ} (hc : 0 < c)
    (hEq : ∀ᶠ z in 𝓝 (chartAt ℂ a a),
      R a z = (c : ℂ) * q (subgroupQuotientProj b H a) z) :
    let G := subgroupQuotientProj b H
    (∀ y, ∀ z ∈ pbDom G univ y, R y z = (c : ℂ) * pbQD q G y z) ∧
      ∀ x : B, (G ⁻¹' {x}).Finite := by
  intro G
  let Z := SubgroupQuotient b H
  let hG := isCoveringMap_subgroupQuotientProj b H
  let : SecondCountableTopology Z := hG.secondCountableTopology
  have hd (y : Z) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G y :=
    (contMDiff_limitingCoverProj b H).contMDiffAt.mdifferentiableAt (by decide)
  have hC : IsCoveringMap (fun y : (univ : Set Z) => G y) :=
    hG.comp_homeomorph (Homeomorph.Set.univ Z)
  have hz : chartAt ℂ a a ∈ (chartAt ℂ a).target :=
    (chartAt ℂ a).map_source (mem_chart_source ℂ a)
  have hzb : chartAt ℂ a a ∈ (chartAt ℂ (G a)).target := by
    rw [chartAt_limitingCover_apply]
    exact (chartAt ℂ (G a)).map_source (mem_chart_source ℂ (G a))
  have he : ∀ᶠ z in 𝓝 (chartAt ℂ a a), R a z = (c : ℂ) * pbQD q G a z := by
    filter_upwards [hEq, (chartAt ℂ a).open_target.mem_nhds hz,
      (chartAt ℂ (G a)).open_target.mem_nhds hzb] with z h h1 h2
    rw [h, pbQD_limitingCover_eq_base q a h1 h2]
  have hGlobal := eq_const_mul_pbQD_of_eventuallyEq hq hR isOpen_univ isPreconnected_univ
    hG.continuous.continuousOn (fun y _ => hd y) (mem_univ a) he
  refine ⟨fun y => hGlobal y (mem_univ y), fun x => ?_⟩
  let : Finite ((fun y : (univ : Set Z) => G y) ⁻¹' {x}) :=
    finite_fibre_of_finite_area_liftQD hq hqn hR hfin isOpen_univ hC (fun y _ => hd y) hc hGlobal x
  let g (y : G ⁻¹' {x}) : ((fun y : (univ : Set Z) => G y) ⁻¹' {x}) :=
    ⟨⟨y, mem_univ _⟩, y.2⟩
  let : Finite (G ⁻¹' {x}) := Finite.of_injective g (fun y z he =>
    Subtype.ext (congrArg (fun u => (u.val : Z)) he))
  exact Set.toFinite _

end Thurston
