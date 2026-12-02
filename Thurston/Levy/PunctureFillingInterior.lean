module

public import Thurston.Levy.HolomorphicFilledMaps
public import Thurston.Cylinder.CompMapU
public import Thurston.MS.LocalInverse

@[expose] public section

/-! # The conformal inclusion of the punctured part in the filled cover -/

open Set Filter Function Metric Topology TauCeti
open scoped Manifold ContDiff
noncomputable section
namespace Thurston

/-- A holomorphic homeomorphism of Riemann surfaces has a
holomorphic inverse by the local inverse theorem. -/
theorem mdifferentiable_homeomorph_symm_of_mdifferentiable
    {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    (e : X ≃ₜ Y) (hd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e.symm := by
  intro y
  let x := e.symm y
  obtain ⟨s, hs, he, hs'⟩ := MS.exists_holomorphic_localInverse (u := x)
    (Eventually.of_forall hd) ⟨univ, univ_mem, e.injective.injOn⟩
  have hds : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) s y := by
    simpa only [x, e.apply_symm_apply] using hs.self_of_nhds
  refine hds.congr_of_eventuallyEq ?_
  filter_upwards [show ∀ᶠ z in 𝓝 y, e (s z) = z by simpa only [x, e.apply_symm_apply] using hs']
    with z hz
  exact e.injective ((e.apply_symm_apply z).trans hz.symm)

local notation "𝔻*" => Set.Elem (ball (0 : ℂ) 1 \ {0})

variable {X I : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  (φ : I → 𝔻* → X) (hφ : ∀ i, IsOpenEmbedding (φ i))

/-- The open subset of the filling consisting of the original surface. -/
def punctureFillingInterior : TopologicalSpace.Opens (PunctureFilling φ) :=
  ⟨range (PunctureFilling.incl φ), (PunctureFilling.isOpenEmbedding_incl
    (fun i => (hφ i).continuous)).isOpen_range⟩

/-- The original surface with values in the open punctured subset. -/
def punctureFillingInteriorEquiv : X ≃ₜ punctureFillingInterior φ hφ :=
  (PunctureFilling.isOpenEmbedding_incl (fun i => (hφ i).continuous)).isEmbedding.toHomeomorph

theorem range_incl_eq_compl_range_centres :
    range (PunctureFilling.incl φ) = (range (PunctureFilling.center φ))ᶜ := by
  ext x
  refine PunctureFilling.induction ?_ ?_ x
  · intro y
    exact iff_of_true (mem_range_self y) (by
      rintro ⟨i, hi⟩
      exact PunctureFilling.incl_ne_center y i hi.symm)
  · intro i
    exact iff_of_false (by
      rintro ⟨y, hy⟩
      exact PunctureFilling.incl_ne_center y i hy) (by
        intro hn
        exact hn (mem_range_self i))

/-- The interior inclusion and its inverse on the open punctured
subset are holomorphic for the filled manifold atlas. -/
theorem punctureFillingInteriorEquiv_holomorphic [IsManifold 𝓘(ℂ) ω X]
    (hsep : Pairwise fun i j => Disjoint (range (φ i)) (range (φ j)))
    (hhol : ∀ i, puncturedEndChart φ hφ i ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X) :
    letI := punctureFillingChartedSpace φ hφ
    let e := punctureFillingInteriorEquiv φ hφ
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e.symm := by
  letI := punctureFillingChartedSpace φ hφ
  let e := punctureFillingInteriorEquiv φ hφ
  change MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e.symm
  letI : IsManifold 𝓘(ℂ) ω (PunctureFilling φ) := isManifold_punctureFilling φ hφ hsep hhol
  have hI (x : X) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (PunctureFilling.incl φ) x := by
    let a := chartAt ℂ x
    let A := fillingInteriorChart φ hφ a
    have hx : x ∈ a.source := mem_chart_source ℂ x
    have hA : A ∈ atlas ℂ (PunctureFilling φ) := Or.inl (mem_image_of_mem _ (chart_mem_atlas ℂ x))
    have hAx : PunctureFilling.incl φ x ∈ A.source := mem_image_of_mem _ hx
    apply mdifferentiableAt_of_holomorphic_chart_expression
      (IsManifold.subset_maximalAtlas (chart_mem_atlas ℂ x))
      (IsManifold.subset_maximalAtlas hA) hx hAx PunctureFilling.continuous_incl.continuousAt
    refine differentiableAt_id.congr_of_eventuallyEq ?_
    filter_upwards [a.open_target.mem_nhds (a.map_source hx)] with z hz
    change A (PunctureFilling.incl φ (a.symm z)) = z
    rw [fillingInteriorChart_apply, a.right_inv hz]
  have hd (x : X) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e x := mdifferentiableAt_of_val' (hI x)
  exact ⟨hd, mdifferentiable_homeomorph_symm_of_mdifferentiable e hd⟩

/-- In the filled atlas, the full cap parametrisation is conformal
at its centre as well as away from the centre. -/
theorem fillingDiscChart_symm_holomorphic [IsManifold 𝓘(ℂ) ω X]
    (hsep : Pairwise fun i j => Disjoint (range (φ i)) (range (φ j)))
    (hhol : ∀ i, puncturedEndChart φ hφ i ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X)
    (i : I) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    letI := punctureFillingChartedSpace φ hφ
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fillingDiscChart φ hφ i).symm z := by
  letI := punctureFillingChartedSpace φ hφ
  letI : IsManifold 𝓘(ℂ) ω (PunctureFilling φ) := isManifold_punctureFilling φ hφ hsep hhol
  have hA : fillingDiscChart φ hφ i ∈ atlas ℂ (PunctureFilling φ) := Or.inr (mem_range_self i)
  exact mdifferentiableAt_atlas_symm hA (by simpa using hz)

end Thurston
