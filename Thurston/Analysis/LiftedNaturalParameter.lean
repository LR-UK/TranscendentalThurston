module

public import Thurston.Analysis.NormalisedRayParameter
public import Thurston.Cylinder.LiftQD

@[expose] public section

/-! # Natural parameters on the source are lifted through the regular holomorphic covering -/

open Set Filter Function Topology LiZhongQC
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- A continuously lifted parametrisation through a locally injective
holomorphic map is holomorphic. Its lifted differential has the same
constant coefficient as the parametrisation downstairs. -/
theorem exists_lifted_naturalParameter_deriv {G : Y → X} {e : ℂ → Y} {F : ℂ → X}
    (he : ContinuousAt e 0) (hF : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F 0)
    (hGe : ∀ᶠ y in 𝓝 (e 0), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G y)
    (hGi : ∃ N ∈ 𝓝 (e 0), InjOn G N)
    (heq : G ∘ e =ᶠ[𝓝 0] F)
    (q : X → ℂ → ℂ) {a d : ℂ}
    (hF' : HasDerivAt (fun z => chartAt ℂ (F 0) (F z)) d 0)
    (hq : q (F 0) (chartAt ℂ (F 0) (F 0)) * d ^ 2 = a) (y : Y)
    (hys : e 0 ∈ (chartAt ℂ y).source) :
    ∃ c : ℂ, HasDerivAt (fun z => chartAt ℂ y (e z)) c 0 ∧
      liftQD q G y (chartAt ℂ y (e 0)) * c ^ 2 = a := by
  obtain ⟨inv, hi, heL, -⟩ := MS.exists_holomorphic_localInverse hGe hGi
  have hG0 : G (e 0) = F 0 := heq.self_of_nhds
  have hInv : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) inv (F 0) := hG0 ▸ hi.self_of_nhds
  have hed : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e 0 := by
    refine (hInv.comp 0 hF).congr_of_eventuallyEq ?_
    filter_upwards [he.eventually heL, heq] with z hz hz'
    exact hz.symm.trans (congrArg inv hz')
  let x := F 0
  let ey := chartAt ℂ y
  let ex := chartAt ℂ x
  let b := fun w => ey (e w)
  let c := deriv b 0
  have hxs : x ∈ ex.source := mem_chart_source ℂ x
  have ht : ey (e 0) ∈ ey.target := ey.map_source hys
  have hby : ey.symm (b 0) = e 0 := ey.left_inv hys
  have hb' : DifferentiableAt ℂ b 0 := mdifferentiableAt_iff_differentiableAt.1
    ((mdifferentiableAt_atlas (chart_mem_atlas ℂ y) hys).comp 0 hed)
  refine ⟨c, hb'.hasDerivAt, ?_⟩
  let g := MS.pairExpr G y x
  have hGd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G (ey.symm (b 0)) := by
    rw [hby]
    exact hGe.self_of_nhds
  have hGxs : (G ∘ ey.symm) (b 0) ∈ ex.source := by
    change G (ey.symm (b 0)) ∈ ex.source
    rw [hby, show G (e 0) = x from hG0]
    exact hxs
  have hg' : DifferentiableAt ℂ g (b 0) := mdifferentiableAt_iff_differentiableAt.1
    ((mdifferentiableAt_atlas (chart_mem_atlas ℂ x) hGxs).comp (b 0)
      (hGd.comp (b 0) (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ y) ht)))
  have hcomp : g ∘ b =ᶠ[𝓝 0] fun z => ex (F z) := by
    filter_upwards [heq, he.eventually (ey.open_source.mem_nhds hys)] with z hz hz'
    change ex (G (ey.symm (ey (e z)))) = ex (F z)
    rwa [ey.left_inv hz', show G (e z) = F z from hz]
  have hder : deriv g (b 0) * c = d := by
    rw [← deriv_comp 0 hg' hb', hcomp.deriv_eq]
    exact hF'.deriv
  change liftQD q G y (ey (e 0)) * c ^ 2 = a
  unfold liftQD
  rw [show (chartAt ℂ y).symm (ey (e 0)) = e 0 from ey.left_inv hys, hG0]
  change (q x (ex x) * deriv g (b 0) ^ 2) * c ^ 2 = a
  rwa [mul_assoc, ← mul_pow, hder]

end Thurston
