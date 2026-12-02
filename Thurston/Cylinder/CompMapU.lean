module

public import Thurston.Cylinder.CompositePullback
public import Thurston.Cylinder.RayTeich
public import Thurston.Cylinder.LiftQD

@[expose] public section

/-! # The composite into the punctured surface (ANSWER Q0011)

An internal total representative `compMapU : Y → U₀` of the composite `compMap f M k`, with a fixed
fallback value where the composite misses `U₀`. It agrees with the composite wherever the latter lands
in `U₀`, hence near every point of the regular domain mapped into `U₀`, and is holomorphic there
(`mdifferentiableAt_compMap`, `mdifferentiableAt_of_val`). The lifted differential on `Y` is
`liftQD q (compMapU …)`, used only on supports inside `V`.

* `mdifferentiableAt_of_val'`, `compMapU`, `compMapU_val`, `compMapU_eventuallyEq`,
  `mdifferentiableAt_compMapU`, `liftQD_compMapU` (lifted coefficient at the base point).
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

universe u

variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S]
  {f : SurfaceDynamics.LocalMap S}


omit [IsManifold 𝓘(ℂ) 1 S] in
/-- **A map from a surface into an open subset is holomorphic if its composite with the inclusion
is** (charts of an open subset restrict the ambient charts). -/
theorem mdifferentiableAt_of_val' {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {U : TopologicalSpace.Opens X}
    {g : M → U} {x : M} (h : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun w => (g w : X)) x) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g x := by
  rw [mdifferentiableAt_iff_target] at h ⊢
  exact ⟨(Topology.IsEmbedding.subtypeVal.continuousAt_iff).2 h.1, h.2⟩
/-- The composite as a total map into `U₀`, with fallback value `p₀`. -/
def compMapU (f : SurfaceDynamics.LocalMap S) (M : ℕ → MarkedStructure S) (k : ℕ)
    (U₀ : TopologicalSpace.Opens (M 0).carrier) (p₀ : U₀) (y : (M k).carrier) : U₀ := by
  classical
  exact if h : compMap f M k y ∈ U₀ then ⟨compMap f M k y, h⟩ else p₀

theorem compMapU_val {M : ℕ → MarkedStructure S} {k : ℕ} {U₀ : TopologicalSpace.Opens (M 0).carrier}
    {p₀ : U₀} {y : (M k).carrier} (h : compMap f M k y ∈ U₀) :
    (compMapU f M k U₀ p₀ y : (M 0).carrier) = compMap f M k y := by
  classical
  simp [compMapU, h]

/-- Near a point of the regular domain mapped into `U₀`, `compMapU` is the composite. -/
theorem compMapU_eventuallyEq {M : ℕ → MarkedStructure S} {k : ℕ} (hc : IsPullbackChain f M k)
    {U₀ : TopologicalSpace.Opens (M 0).carrier} (p₀ : U₀) {y : (M k).carrier}
    (hy : (M k).marking.symm y ∈ f.iterateDomain k) (hU : compMap f M k y ∈ U₀) :
    (fun w => (compMapU f M k U₀ p₀ w : (M 0).carrier)) =ᶠ[𝓝 y] compMap f M k := by
  have hcont := (mdifferentiableAt_compMap hc y hy).continuousAt
  filter_upwards [hcont.eventually (U₀.isOpen.mem_nhds hU)] with w hw
  exact compMapU_val hw

/-- **`compMapU` is holomorphic** at points of the regular domain mapped into `U₀`. -/
theorem mdifferentiableAt_compMapU {M : ℕ → MarkedStructure S} {k : ℕ} (hc : IsPullbackChain f M k)
    {U₀ : TopologicalSpace.Opens (M 0).carrier} (p₀ : U₀) {y : (M k).carrier}
    (hy : (M k).marking.symm y ∈ f.iterateDomain k) (hU : compMap f M k y ∈ U₀) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (compMapU f M k U₀ p₀) y :=
  mdifferentiableAt_of_val' ((mdifferentiableAt_compMap hc y hy).congr_of_eventuallyEq
    (compMapU_eventuallyEq hc p₀ hy hU))


/-- **The lifted coefficient of `compMapU` at the base point** (ANSWER Q0011, L6(d)(i')): at a point
of the regular domain mapped into `U₀`, `liftQD q compMapU` in the preferred chart equals
`q_p(φ_p p) · P'²`, `P` the chart expression of the composite (as in
`exists_local_stretch_form_ray_nat`). -/
theorem liftQD_compMapU {M : ℕ → MarkedStructure S} {k : ℕ} (hc : IsPullbackChain f M k)
    {U₀ : TopologicalSpace.Opens (M 0).carrier} (p₀ : U₀) {q : U₀ → ℂ → ℂ} {y : (M k).carrier}
    (hy : (M k).marking.symm y ∈ f.iterateDomain k) (hU : compMap f M k y ∈ U₀) :
    liftQD q (compMapU f M k U₀ p₀) y (chartAt ℂ y y) =
      q ⟨compMap f M k y, hU⟩ (chartAt ℂ (⟨compMap f M k y, hU⟩ : U₀) ⟨compMap f M k y, hU⟩) *
        deriv (fun w => chartAt ℂ (compMap f M k y) (compMap f M k ((chartAt ℂ y).symm w)))
          (chartAt ℂ y y) ^ 2 := by
  have hyy : y ∈ (chartAt ℂ y).source := mem_chart_source ℂ y
  have hzt : chartAt ℂ y y ∈ (chartAt ℂ y).target := (chartAt ℂ y).map_source hyy
  have hs : (chartAt ℂ y).symm (chartAt ℂ y y) = y := (chartAt ℂ y).left_inv hyy
  have hG : compMapU f M k U₀ p₀ y = ⟨compMap f M k y, hU⟩ := Subtype.ext (compMapU_val hU)
  have ht : Tendsto (chartAt ℂ y).symm (𝓝 (chartAt ℂ y y)) (𝓝 y) := by
    have := ((chartAt ℂ y).continuousAt_symm hzt).tendsto
    rwa [hs] at this
  have hev := ht.eventually (compMapU_eventuallyEq hc p₀ hy hU)
  unfold liftQD
  rw [hs, hG]
  congr 2
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [hev] with z' hz'
  show chartAt ℂ ((⟨compMap f M k y, hU⟩ : U₀) : (M 0).carrier)
      ((compMapU f M k U₀ p₀ ((chartAt ℂ y).symm z') : U₀) : (M 0).carrier) = _
  rw [hz']
end Thurston
