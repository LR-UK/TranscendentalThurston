module

public import Thurston.Analysis.ContinuousHolomorphicRoots
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

/-! # Pulling back a complex atlas through local power charts -/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section
namespace Thurston

/-- Power coordinates for a topological map, using holomorphic
coordinates on its target. -/
structure BranchedPullbackAtlas {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] (f : X → Y) where
  sourceChart : X → OpenPartialHomeomorph X ℂ
  targetChart : X → OpenPartialHomeomorph Y ℂ
  degree : X → ℕ
  mem_source (x : X) : x ∈ (sourceChart x).source
  target_analytic (x : X) : targetChart x ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Y
  degree_ne_zero (x : X) : degree x ≠ 0
  mapsTo (x : X) : MapsTo f (sourceChart x).source (targetChart x).source
  power (x : X) : ∀ z ∈ (sourceChart x).target,
    targetChart x (f ((sourceChart x).symm z)) = z ^ degree x

namespace BranchedPullbackAtlas

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace ℂ Y]
  {f : X → Y} (A : BranchedPullbackAtlas f)

/-- The source coordinate family is a charted-space structure on
the original topological carrier. -/
@[instance_reducible]
def chartedSpace : ChartedSpace ℂ X where
  atlas := range A.sourceChart
  chartAt := A.sourceChart
  mem_chart_source := A.mem_source
  chart_mem_atlas := fun x => mem_range_self x

/-- Transition maps are holomorphic. A positive power of each
transition is a holomorphic target coordinate change. -/
theorem differentiableOn_transition
    [IsManifold 𝓘(ℂ) ω Y] (x y : X) :
    DifferentiableOn ℂ (A.sourceChart y ∘ (A.sourceChart x).symm)
      ((A.sourceChart x).target ∩ (A.sourceChart x).symm ⁻¹' (A.sourceChart y).source) := by
  let e := A.sourceChart x
  let e' := A.sourceChart y
  let a := A.targetChart x
  let b := A.targetChart y
  let V := e.target ∩ e.symm ⁻¹' e'.source
  let T := e' ∘ e.symm
  have hV : IsOpen V := e.symm.isOpen_inter_preimage e'.open_source
  have hVc : ContinuousOn T V := e'.continuousOn.comp
    (e.continuousOn_symm.mono inter_subset_left) (fun _ h => h.2)
  have hVi : InjOn T V := by
    intro z hz w hw h
    exact e.symm.injOn hz.1 hw.1 (e'.injOn hz.2 hw.2 h)
  have htarget : ContDiffOn ℂ ω (b ∘ a.symm) (a.target ∩ a.symm ⁻¹' b.source) := by
    have h := (IsManifold.compatible_of_mem_maximalAtlas (A.target_analytic x) (A.target_analytic y)).1
    simpa only [contDiffPregroupoid, mfld_simps] using h
  have hmap : MapsTo (fun z : ℂ => z ^ A.degree x) V (a.target ∩ a.symm ⁻¹' b.source) := by
    intro z hz
    have ha : f (e.symm z) ∈ a.source := A.mapsTo x (e.map_target hz.1)
    have hb : f (e.symm z) ∈ b.source := A.mapsTo y hz.2
    change z ^ A.degree x ∈ a.target ∩ a.symm ⁻¹' b.source
    rw [← A.power x z hz.1]
    exact ⟨a.map_source ha, by change a.symm (a (f (e.symm z))) ∈ b.source; rwa [a.left_inv ha]⟩
  have hpow : DifferentiableOn ℂ (fun z => T z ^ A.degree y) V := by
    refine (htarget.differentiableOn (by simp) |>.comp
      ((differentiable_id.pow (A.degree x)).differentiableOn) hmap).congr ?_
    intro z hz
    have ha : f (e.symm z) ∈ a.source := A.mapsTo x (e.map_target hz.1)
    have hb := A.power y (e' (e.symm z)) (e'.map_source hz.2)
    change (T z) ^ A.degree y = b (a.symm (z ^ A.degree x))
    rw [← A.power x z hz.1, a.left_inv ha, ← e'.left_inv hz.2]
    exact hb.symm
  exact differentiableOn_of_differentiableOn_pow hV (A.degree_ne_zero y) hVc hVi hpow

/-- The pulled-back atlas supplies a Riemann surface structure. -/
theorem isManifold [IsManifold 𝓘(ℂ) ω Y] :
    letI := A.chartedSpace
    IsManifold 𝓘(ℂ) ω X := by
  let _ := A.chartedSpace
  refine isManifold_of_contDiffOn 𝓘(ℂ) ω _ fun a b ha hb => ?_
  change a ∈ range A.sourceChart at ha
  change b ∈ range A.sourceChart at hb
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  simp only [mfld_simps]
  exact (A.differentiableOn_transition x y).contDiffOn
    ((A.sourceChart x).symm.isOpen_inter_preimage (A.sourceChart y).open_source)

/-- In the pulled-back structure the original topological map is holomorphic. -/
theorem mdifferentiable [IsManifold 𝓘(ℂ) ω Y] :
    letI := A.chartedSpace
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f := by
  let _ := A.chartedSpace
  let _ := A.isManifold
  intro x
  let e := A.sourceChart x
  let a := A.targetChart x
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X :=
    IsManifold.subset_maximalAtlas (show e ∈ range A.sourceChart from mem_range_self x)
  have ha : a ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 Y :=
    IsManifold.maximalAtlas_subset_of_le (by simp) (A.target_analytic x)
  have hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f e.source := by
    apply (mdifferentiableOn_iff_of_mem_maximalAtlas' he ha Subset.rfl (A.mapsTo x)).2
    simp only [mfld_simps]
    refine ((differentiable_id.pow (A.degree x)).differentiableOn).congr ?_
    rintro z ⟨w, hw, rfl⟩
    exact A.power x (e w) (e.map_source hw)
  exact hf.mdifferentiableAt (e.open_source.mem_nhds (A.mem_source x))

end BranchedPullbackAtlas
end Thurston
