module

public import Thurston.Levy.FiniteHolomorphicCollars
public import Mathlib.Topology.Algebra.Group.Basic

@[expose] public section

/-! # Disjoint holomorphic coordinate discs about a finite set of points -/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

/-- A finite set of distinct points in an open subset admits pairwise
disjoint closed round coordinate discs, with each point at its centre. -/
theorem exists_disjoint_holomorphic_coordinate_discs
    {I X : Type*} [Finite I] [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] (p : I → X) (hp : Injective p)
    {U : Set X} (hU : IsOpen U) (hpU : ∀ i, p i ∈ U) :
    ∃ (r : I → ℝ) (f : I → ℂ → X),
      (∀ i, 0 < r i ∧ f i 0 = p i ∧ MapsTo (f i) (closedBall 0 (r i)) U ∧
        InjOn (f i) (closedBall 0 (r i)) ∧
        (∀ z ∈ closedBall 0 (r i), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (f i) z) ∧
        IsOpenEmbedding (fun z : ↥(ball (0 : ℂ) (r i)) => f i z)) ∧
      Pairwise fun i j => Disjoint (f i '' closedBall 0 (r i)) (f j '' closedBall 0 (r j)) := by
  classical
  let S (i : I) : Set X := {p i}
  have hSep : Pairwise fun i j => Disjoint (S i) (S j) :=
    fun _ _ h => disjoint_singleton.2 (fun h' => h (hp h'))
  obtain ⟨W, hW, hWsep⟩ :=
    exists_pairwise_disjoint_open_of_compact_family S (fun i => isCompact_singleton) hSep
  have h (i : I) : ∃ (r : ℝ) (f : ℂ → X),
      0 < r ∧ f 0 = p i ∧ MapsTo f (closedBall 0 r) (W i ∩ U) ∧
        InjOn f (closedBall 0 r) ∧ (∀ z ∈ closedBall 0 r, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f z) ∧
        IsOpenEmbedding (fun z : ↥(ball (0 : ℂ) r) => f z) := by
    let e := chartAt ℂ (p i)
    let c := e (p i)
    let V := e.target ∩ e.symm ⁻¹' (W i ∩ U)
    have he : p i ∈ e.source := mem_chart_source ℂ _
    have hc : c ∈ V := ⟨e.map_source he, by
      change e.symm (e (p i)) ∈ W i ∩ U
      rw [e.left_inv he]
      exact ⟨(hW i).2 (mem_singleton _), hpU i⟩⟩
    have hV : IsOpen V := e.continuousOn_symm.isOpen_inter_preimage e.open_target
      ((hW i).1.inter hU)
    obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 hV c hc
    let r := ε / 2
    have hr : 0 < r := by dsimp [r]; positivity
    let T (z : ℂ) := c + z
    let f := e.symm ∘ T
    have hTV : MapsTo T (closedBall 0 r) V := by
      intro z hz
      apply hεV
      rw [mem_ball, show dist (T z) c = ‖z‖ by simp [T, dist_eq_norm]]
      have hz' := mem_closedBall_zero_iff.1 hz
      dsimp [r] at hz'
      linarith
    have hf0 : f 0 = p i := by simpa only [f, T, comp_apply, add_zero] using e.left_inv he
    have hfMap : MapsTo f (closedBall 0 r) (W i ∩ U) := fun z hz => (hTV hz).2
    have hfInj : InjOn f (closedBall 0 r) := by
      intro z hz w hw heq
      exact add_left_cancel (e.symm.injOn (hTV hz).1 (hTV hw).1 heq)
    have hfHol : ∀ z ∈ closedBall 0 r, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f z := by
      intro z hz
      apply (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ (p i)) (hTV hz).1).comp z
      apply mdifferentiableAt_iff_differentiableAt.2
      dsimp [T]
      fun_prop
    refine ⟨r, f, hr, hf0, hfMap, hfInj, hfHol, ?_⟩
    apply IsOpenEmbedding.of_continuous_injective_isOpenMap
    · exact continuousOn_iff_continuous_domRestrict.1
        (fun z hz => (hfHol z (ball_subset_closedBall hz)).continuousAt.continuousWithinAt)
    · exact fun z w h => Subtype.ext (hfInj (ball_subset_closedBall z.2)
        (ball_subset_closedBall w.2) h)
    · intro S hS
      let g : ↥(ball (0 : ℂ) r) → ℂ := T ∘ Subtype.val
      have hGo : IsOpenMap g :=
        (isOpenMap_add_left c).comp (isOpen_ball.isOpenEmbedding_subtypeVal.isOpenMap)
      have hgDom : g '' S ⊆ e.target := by
        rintro _ ⟨z, -, rfl⟩
        exact (hTV (ball_subset_closedBall z.2)).1
      have hS' := e.isOpen_image_symm_of_subset_target (hGo _ hS) hgDom
      rwa [image_image] at hS'
  choose r f hr hf0 hfU hfI hfH hfE using h
  refine ⟨r, f, fun i => ⟨hr i, hf0 i, (hfU i).mono_right inter_subset_right, hfI i, hfH i, hfE i⟩, ?_⟩
  exact fun i j hij => (hWsep hij).mono (image_subset_iff.2 ((hfU i).mono_right inter_subset_left))
    (image_subset_iff.2 ((hfU j).mono_right inter_subset_left))

end Thurston
