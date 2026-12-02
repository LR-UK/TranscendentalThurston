module

public import Thurston.Levy.PunctureFillingManifold
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas

@[expose] public section

/-! # Holomorphic continuation of the cover maps across filled caps -/

open Set Filter Metric Topology TauCeti
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

/-- Holomorphy can be checked in any pair of maximal-atlas coordinates
whose sources contain the given point and its image. -/
theorem mdifferentiableAt_of_holomorphic_chart_expression
    {E Y : Type*} [TopologicalSpace E] [ChartedSpace ℂ E] [IsManifold 𝓘(ℂ) 1 E]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y]
    {f : E → Y} {x : E} {a : OpenPartialHomeomorph E ℂ} {b : OpenPartialHomeomorph Y ℂ}
    (ha : a ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 E)
    (hb : b ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 Y)
    (hxa : x ∈ a.source) (hyb : f x ∈ b.source) (hc : ContinuousAt f x)
    (hd : DifferentiableAt ℂ (b ∘ f ∘ a.symm) (a x)) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x := by
  let g : ℂ → ℂ := b ∘ f ∘ a.symm
  have hga : g (a x) = b (f x) := by simp [g, Function.comp_def, a.left_inv hxa]
  have ha' := mdifferentiableAt_of_mem_maximalAtlas ha hxa
  have hb' := mdifferentiableAt_symm_of_mem_maximalAtlas hb (b.map_source hyb)
  have hg : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g (a x) :=
    mdifferentiableAt_iff_differentiableAt.2 hd
  have hbd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) b.symm ((g ∘ a) x) := by
    change MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) b.symm (g (a x))
    rwa [hga]
  apply (hbd.comp x (hg.comp x ha')).congr_of_eventuallyEq
  filter_upwards [a.open_source.mem_nhds hxa, hc.eventually (b.open_source.mem_nhds hyb)] with u hu hv
  change f u = b.symm (b (f (a.symm (a u))))
  rw [a.left_inv hu, b.left_inv hv]

local notation "𝔻*" => Set.Elem (ball (0 : ℂ) 1 \ {0})

/-- In the filled atlases the extended one-step map is holomorphic. Its
interior chart expression is the original one and its cap chart expression
is the full power map, including at the cap centre. -/
theorem mdifferentiable_filling_map_of_power_models
    {E Y I J : Type*} [TopologicalSpace E] [ChartedSpace ℂ E] [IsManifold 𝓘(ℂ) ω E]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    (φ : I → 𝔻* → E) (ψ : J → 𝔻* → Y)
    (hφ : ∀ i, IsOpenEmbedding (φ i)) (hψ : ∀ j, IsOpenEmbedding (ψ j))
    (hφsep : Pairwise fun i j => Disjoint (range (φ i)) (range (φ j)))
    (hψsep : Pairwise fun i j => Disjoint (range (ψ i)) (range (ψ j)))
    (hφhol : ∀ i, puncturedEndChart φ hφ i ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω E)
    (hψhol : ∀ j, puncturedEndChart ψ hψ j ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Y)
    {f : E → Y} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (κ : I → J) (d : I → ℕ)
    (hd : ∀ i, 0 < d i)
    (hpower : ∀ i z, f (φ i z) = ψ (κ i) (puncturedDiscPow (hd i).ne' z)) :
    letI := punctureFillingChartedSpace φ hφ
    letI := punctureFillingChartedSpace ψ hψ
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (PunctureFilling.map (φ := φ) (φ' := ψ) f κ) := by
  letI := punctureFillingChartedSpace φ hφ
  letI := punctureFillingChartedSpace ψ hψ
  letI : IsManifold 𝓘(ℂ) ω (PunctureFilling φ) := isManifold_punctureFilling φ hφ hφsep hφhol
  letI : IsManifold 𝓘(ℂ) ω (PunctureFilling ψ) := isManifold_punctureFilling ψ hψ hψsep hψhol
  let F := PunctureFilling.map (φ := φ) (φ' := ψ) f κ
  obtain ⟨hc, hcap⟩ := continuous_filling_map_of_power_models φ ψ hf.continuous κ d hd hpower
  have ha (x : E) : fillingInteriorChart φ hφ (chartAt ℂ x) ∈ atlas ℂ (PunctureFilling φ) :=
    Or.inl (mem_image_of_mem _ (chart_mem_atlas ℂ x))
  have hb (y : Y) : fillingInteriorChart ψ hψ (chartAt ℂ y) ∈ atlas ℂ (PunctureFilling ψ) :=
    Or.inl (mem_image_of_mem _ (chart_mem_atlas ℂ y))
  refine PunctureFilling.induction ?_ ?_
  · intro x
    let a := chartAt ℂ x
    let b := chartAt ℂ (f x)
    have hx : x ∈ a.source := mem_chart_source ℂ x
    have hy : f x ∈ b.source := mem_chart_source ℂ (f x)
    let A := fillingInteriorChart φ hφ a
    let B := fillingInteriorChart ψ hψ b
    have hAx : PunctureFilling.incl φ x ∈ A.source := mem_image_of_mem _ hx
    have hBy : F (PunctureFilling.incl φ x) ∈ B.source := by
      rw [show F (PunctureFilling.incl φ x) = PunctureFilling.incl ψ (f x) from
        PunctureFilling.map_incl f κ x]
      exact mem_image_of_mem _ hy
    apply mdifferentiableAt_of_holomorphic_chart_expression
      (IsManifold.subset_maximalAtlas (ha x)) (IsManifold.subset_maximalAtlas (hb (f x)))
      hAx hBy hc.continuousAt
    rw [fillingInteriorChart_apply]
    have hb' := mdifferentiableAt_atlas (I := 𝓘(ℂ)) (chart_mem_atlas ℂ (f x)) hy
    have ha' := mdifferentiableAt_atlas_symm (I := 𝓘(ℂ)) (chart_mem_atlas ℂ x) (a.map_source hx)
    have hx' : a.symm (a x) = x := a.left_inv hx
    have hmd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (b ∘ f ∘ a.symm) (a x) := by
      have hbf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (b ∘ f) x := hb'.comp x (hf x)
      exact (hx'.symm ▸ hbf).comp (a x) ha'
    refine (mdifferentiableAt_iff_differentiableAt.1 hmd).congr_of_eventuallyEq ?_
    exact Eventually.of_forall fun z => by
      change B (F (A.symm z)) = b (f (a.symm z))
      rw [show A.symm z = PunctureFilling.incl φ (a.symm z) from rfl,
        show F (PunctureFilling.incl φ (a.symm z)) = PunctureFilling.incl ψ (f (a.symm z)) from
          PunctureFilling.map_incl f κ (a.symm z)]
      exact fillingInteriorChart_apply ψ hψ b _
  · intro i
    let A := fillingDiscChart φ hφ i
    let B := fillingDiscChart ψ hψ (κ i)
    have hA : A ∈ atlas ℂ (PunctureFilling φ) := Or.inr (mem_range_self i)
    have hB : B ∈ atlas ℂ (PunctureFilling ψ) := Or.inr (mem_range_self (κ i))
    have hAx : PunctureFilling.center φ i ∈ A.source := by
      rw [← PunctureFilling.disc_zero i, fillingDiscChart_source]
      exact mem_range_self 0
    have hBy : F (PunctureFilling.center φ i) ∈ B.source := by
      rw [show F (PunctureFilling.center φ i) = PunctureFilling.center ψ (κ i) from
        PunctureFilling.map_center f κ i]
      rw [← PunctureFilling.disc_zero (κ i), fillingDiscChart_source]
      exact mem_range_self 0
    apply mdifferentiableAt_of_holomorphic_chart_expression
      (IsManifold.subset_maximalAtlas hA) (IsManifold.subset_maximalAtlas hB) hAx hBy hc.continuousAt
    rw [← PunctureFilling.disc_zero i, fillingDiscChart_apply]
    change DifferentiableAt ℂ (B ∘ F ∘ A.symm) 0
    have hpow : DifferentiableAt ℂ (fun z : ℂ => z ^ d i) 0 := by fun_prop
    refine hpow.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (show (0 : ℝ) < 1 from one_pos))] with z hz
    let v : ↥(ball (0 : ℂ) 1) := ⟨z, hz⟩
    have hFv := congrFun (hcap i) v
    change B (F (A.symm z)) = z ^ d i
    rw [show A.symm z = PunctureFilling.disc φ i v from fillingDiscChart_symm φ hφ i v]
    change F (PunctureFilling.disc φ i v) =
      PunctureFilling.disc ψ (κ i) (filledDiscPow (hd i) v) at hFv
    rw [hFv]
    exact fillingDiscChart_apply ψ hψ (κ i) (filledDiscPow (hd i) v)

end Thurston
