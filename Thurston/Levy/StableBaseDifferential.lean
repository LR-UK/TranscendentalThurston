module

public import Thurston.Levy.PunctureFillingInterior
public import Thurston.Levy.LimitingCoverChartProjection
public import Thurston.Analysis.HolomorphicPullbackNorm
public import TauCeti.AlgebraicTopology.UniversalCover.Classification.Existence

@[expose] public section

/-! # The limiting base differential from the trivial covering level -/

open Set Filter Function Topology LiZhongQC TauCeti TauCeti.UniversalCover
open scoped Manifold ContDiff
noncomputable section
namespace Thurston

/-- The trivial covering level defines a quadratic differential on
the base. Its preferred coefficient agrees with the trivial
cover's based coefficient near the distinguished point. -/
theorem exists_base_quadDiff_of_trivial_limiting_cover
    {B : Type*} [TopologicalSpace B] [PathConnectedSpace B] [LocallyPathConnectedSpace B]
    [SemilocallySimplyConnectedSpace B] [SecondCountableTopology B]
    [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ω B] (b : B)
    {R : SubgroupQuotient b (⊤ : Subgroup (FundamentalGroup B b)) → ℂ → ℂ} (hR : IsHolQuadDiff R) :
    let v := (SubgroupQuotient.basepointFiber b ⊤ : SubgroupQuotient b ⊤)
    ∃ Q : B → ℂ → ℂ, IsHolQuadDiff Q ∧ quadDiffNorm Q ≤ quadDiffNorm R ∧
      Q b =ᶠ[𝓝 (chartAt ℂ b b)] R v := by
  intro v
  let Z := SubgroupQuotient b (⊤ : Subgroup (FundamentalGroup B b))
  let e : Z ≃ₜ B := subgroupQuotientTopHomeomorph b
  let G := subgroupQuotientProj b (⊤ : Subgroup (FundamentalGroup B b))
  have he : (e : Z → B) = G := coe_subgroupQuotientTopHomeomorph b
  have hmd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e := by
    rw [he]
    exact (contMDiff_limitingCoverProj b ⊤).mdifferentiable (by decide)
  have hs := mdifferentiable_homeomorph_symm_of_mdifferentiable e hmd
  let Q := liftQDHol R (e.symm : B → Z)
  refine ⟨Q, isHolQuadDiff_liftQDHol hR hs, quadDiffNorm_liftQDHol_le hR hs e.symm.injective, ?_⟩
  let c := chartAt ℂ b
  let z₀ := c b
  let a := chartAt ℂ v
  let S : ℂ → Z := e.symm ∘ c.symm
  have hb : b ∈ c.source := mem_chart_source ℂ b
  have hz₀ : z₀ ∈ c.target := c.map_source hb
  have hv : G v = b := (SubgroupQuotient.basepointFiber b ⊤).2
  have hEv : e v = b := by rw [he]; exact hv
  have hSv : S z₀ = v := by
    change e.symm (c.symm (c b)) = v
    rw [c.left_inv hb]
    exact (congrArg e.symm hEv.symm).trans (e.symm_apply_apply v)
  have hS : ContinuousAt S z₀ := e.symm.continuous.continuousAt.comp (c.continuousAt_symm hz₀)
  have hA : ∀ᶠ z in 𝓝 z₀, S z ∈ a.source :=
    hS.eventually (a.open_source.mem_nhds (hSv.symm ▸ mem_chart_source ℂ v))
  have hId (z : ℂ) (hz : z ∈ c.target) : a (S z) = z := by
    change chartAt ℂ v (S z) = z
    rw [chartAt_limitingCover_apply]
    change chartAt ℂ (G v) (G (e.symm (c.symm z))) = z
    rw [hv, ← he, e.apply_symm_apply]
    exact c.right_inv hz
  filter_upwards [c.open_target.mem_nhds hz₀, hA] with z hz hA
  have hd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) S z :=
    (hs _).comp z (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ b) hz)
  have hI : (fun w => a (S w)) =ᶠ[𝓝 z] id := by
    filter_upwards [c.open_target.mem_nhds hz] with w hw
    exact hId w hw
  have h := pbQD_diagonal_in_chart hR hd v hA
  change pbQD R S z z = R v (a (S z)) * deriv (fun w => a (S w)) z ^ 2 at h
  rw [hId z hz, hI.deriv_eq, deriv_id, one_pow, mul_one] at h
  exact (liftQDHol_eq_pbQD_chart_symm hR hs b hz).trans h

end Thurston
