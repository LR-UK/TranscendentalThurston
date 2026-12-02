module

public import Thurston.Levy.PuncturedCoreBoundary
public import Thurston.Topology.AnnulusSides

@[expose] public section

/-! # Neighbourhoods across the circles of a cut stable surface -/

open Set Filter Function Metric Topology TauCeti
noncomputable section
namespace Thurston

local notation "𝔻*" => Set.Elem (ball (0 : ℂ) 1 \ {0})

/-- The larger cut contains the smaller cut in its interior, since the
larger cut removes strictly smaller closed discs. -/
theorem punctured_core_subset_interior_of_smaller_radii
    {X I : Type*} [TopologicalSpace X] [Finite I]
    (φ : I → 𝔻* → X) (hφ : ∀ i, IsOpenEmbedding (φ i))
    (hsep : Pairwise (Disjoint on fun i => range (φ i)))
    [T2Space (PunctureFilling φ)]
    {t r : I → ℝ} (ht : ∀ i, 0 < t i) (hr₁ : ∀ i, r i < 1) (htr : ∀ i, t i < r i) :
    (⋃ i, φ i '' {z : 𝔻* | ‖(z : ℂ)‖ < r i})ᶜ ⊆
      interior (⋃ i, φ i '' {z : 𝔻* | ‖(z : ℂ)‖ < t i})ᶜ := by
  rw [(interior_frontier_core_of_punctured_caps φ hφ hsep t ht
    (fun i => (htr i).trans (hr₁ i))).1]
  exact compl_subset_compl.2 (iUnion_mono fun i => image_mono fun z hz =>
    (show ‖(z : ℂ)‖ ≤ t i from hz).trans_lt (htr i))

/-- The core has arbitrarily small neighbourhoods of a cut point
whose exterior is connected. They stay in the interior of the
larger cut. -/
theorem exists_preconnected_exterior_in_larger_punctured_core
    {X I : Type*} [TopologicalSpace X] [Finite I]
    (φ : I → 𝔻* → X) (hφ : ∀ i, IsOpenEmbedding (φ i))
    (hsep : Pairwise (Disjoint on fun i => range (φ i)))
    [T2Space (PunctureFilling φ)]
    {t r : I → ℝ} (ht : ∀ i, 0 < t i) (hr₁ : ∀ i, r i < 1) (htr : ∀ i, t i < r i)
    (i : I) {x : X} (hx : x ∈ φ i '' {z : 𝔻* | ‖(z : ℂ)‖ = r i})
    (U : Set X) (hU : U ∈ 𝓝 x) :
    let K := (⋃ j, φ j '' {z : 𝔻* | ‖(z : ℂ)‖ < r j})ᶜ
    let L := (⋃ j, φ j '' {z : 𝔻* | ‖(z : ℂ)‖ < t j})ᶜ
    ∃ W, IsOpen W ∧ x ∈ W ∧ W ⊆ interior L ∧ W ⊆ U ∧ IsPreconnected (W \ K) := by
  intro K L
  obtain ⟨z, hz, rfl⟩ := hx
  let a : 𝔻* → ℂ := Subtype.val
  let P := (φ i) ⁻¹' U ∩ {w : 𝔻* | t i < ‖(w : ℂ)‖}
  have hP : P ∈ 𝓝 z := inter_mem ((hφ i).continuous.continuousAt.preimage_mem_nhds hU)
    ((isOpen_lt continuous_const continuous_subtype_val.norm).mem_nhds (by
      change t i < ‖(z : ℂ)‖
      rw [hz]
      exact htr i))
  have hA : IsOpenEmbedding a := (isOpen_ball.sdiff isClosed_singleton).isOpenEmbedding_subtypeVal
  have hP' : a '' P ∈ 𝓝 (z : ℂ) := by
    rw [← hA.map_nhds_eq z]
    exact Filter.image_mem_map hP
  obtain ⟨δ, hδ, hBall⟩ := Metric.mem_nhds_iff.1 hP'
  let U₀ := a ⁻¹' ball (z : ℂ) δ
  let V := ball (z : ℂ) δ ∩ ball (0 : ℂ) (r i)
  let W := φ i '' U₀
  have hS : U₀ ⊆ P := by
    intro w hw
    obtain ⟨v, hv, he⟩ := hBall hw
    exact hA.injective he ▸ hv
  refine ⟨W, (hφ i).isOpenMap _ (isOpen_ball.preimage hA.continuous),
    ⟨z, mem_ball_self hδ, rfl⟩, ?_, ?_, ?_⟩
  · rw [(interior_frontier_core_of_punctured_caps φ hφ hsep t ht
      (fun j => (htr j).trans (hr₁ j))).1]
    rintro _ ⟨w, hw, rfl⟩ h
    obtain ⟨j, u, hu, he⟩ := mem_iUnion.1 h
    by_cases hij : i = j
    · subst j
      have hT : t i < ‖(w : ℂ)‖ := (hS hw).2
      change ‖(u : ℂ)‖ ≤ t i at hu
      exact (not_le_of_gt hT) ((hφ i).injective he ▸ hu)
    · exact Set.disjoint_left.1 (hsep hij) (mem_range_self w) ⟨u, he⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact (hS hw).1
  · have hEq : W \ K = φ i '' (a ⁻¹' V) := by
      ext y
      constructor
      · rintro ⟨⟨w, hw, rfl⟩, hn⟩
        obtain ⟨j, u, hu, he⟩ := mem_iUnion.1 (not_not.mp hn)
        by_cases hij : i = j
        · subst j
          change ‖(u : ℂ)‖ < r i at hu
          exact ⟨w, ⟨hw, mem_ball_zero_iff.2 ((hφ i).injective he ▸ hu)⟩, rfl⟩
        · exact (Set.disjoint_left.1 (hsep hij) (mem_range_self w) ⟨u, he⟩).elim
      · rintro ⟨w, hw, rfl⟩
        exact ⟨⟨w, hw.1, rfl⟩, fun hn => hn (mem_iUnion.2
          ⟨i, w, mem_ball_zero_iff.1 hw.2, rfl⟩)⟩
    rw [hEq]
    apply IsPreconnected.image _ (φ i) (hφ i).continuous.continuousOn
    apply hA.isEmbedding.isInducing.isPreconnected_image.1
    rw [image_preimage_eq_of_subset]
    · exact ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
    · exact inter_subset_left.trans (hBall.trans (image_subset_range _ _))

/-- Every point on the cut circle is approached from the open core. -/
theorem punctured_core_subset_closure_interior
    {X I : Type*} [TopologicalSpace X] [Finite I]
    (φ : I → 𝔻* → X) (hφ : ∀ i, IsOpenEmbedding (φ i))
    (hsep : Pairwise (Disjoint on fun i => range (φ i)))
    [T2Space (PunctureFilling φ)]
    (r : I → ℝ) (hr : ∀ i, 0 < r i) (hr₁ : ∀ i, r i < 1) :
    let K := (⋃ i, φ i '' {z : 𝔻* | ‖(z : ℂ)‖ < r i})ᶜ
    K ⊆ closure (interior K) := by
  intro K x hx
  obtain ⟨hInt, hFr⟩ := interior_frontier_core_of_punctured_caps φ hφ hsep r hr hr₁
  by_cases hxi : x ∈ interior K
  · exact subset_closure hxi
  have hxf : x ∈ frontier K := ⟨subset_closure hx, hxi⟩
  change frontier K = _ at hFr
  rw [hFr] at hxf
  obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hxf
  let a : 𝔻* → ℂ := Subtype.val
  have ha : IsOpenMap a := (isOpen_ball.sdiff isClosed_singleton).isOpenMap_subtype_val
  let V := (closedBall (0 : ℂ) (r i))ᶜ
  have hcl : z ∈ closure (a ⁻¹' V) := by
    rw [← ha.preimage_closure_eq_closure_preimage continuous_subtype_val]
    change (z : ℂ) ∈ closure V
    change (z : ℂ) ∈ closure (closedBall (0 : ℂ) (r i))ᶜ
    rw [closure_compl, interior_closedBall _ (hr i).ne']
    intro h
    have hlt := mem_ball_zero_iff.1 h
    rw [hz] at hlt
    exact (lt_irrefl _) hlt
  apply closure_mono ?_ (image_closure_subset_closure_image (hφ i).continuous
    (mem_image_of_mem _ hcl))
  change interior K = _ at hInt
  rw [hInt]
  rintro _ ⟨w, hw, rfl⟩ h
  obtain ⟨j, u, hu, he⟩ := mem_iUnion.1 h
  by_cases hij : i = j
  · subst j
    exact hw (by
      change dist (w : ℂ) 0 ≤ r i
      rw [dist_zero_right]
      exact (hφ i).injective he ▸ hu)
  · exact Set.disjoint_left.1 (hsep hij) (mem_range_self w) ⟨u, he⟩


/-- A fixed point of the smooth component stays in the interior of
every sufficiently small common cap cut. -/
theorem eventually_mem_interior_of_common_cap_cut
    {X I : Type*} [TopologicalSpace X] [Finite I]
    (φ : I → 𝔻* → X) (hφ : ∀ i, IsOpenEmbedding (φ i))
    (hsep : Pairwise (Disjoint on fun i => range (φ i)))
    [T2Space (PunctureFilling φ)] (x : X) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ r ∈ Ioo 0 ε,
      x ∈ interior (⋃ i, φ i '' {z : 𝔻* | ‖(z : ℂ)‖ < r})ᶜ := by
  classical
  have hLocal (i : I) : ∀ᶠ r in 𝓝 (0 : ℝ), x ∉ φ i '' {z : 𝔻* | ‖(z : ℂ)‖ ≤ r} := by
    by_cases hi : x ∈ range (φ i)
    · obtain ⟨z, rfl⟩ := hi
      have hz : 0 < ‖(z : ℂ)‖ := norm_pos_iff.2 z.2.2
      filter_upwards [Iio_mem_nhds hz] with r hr
      rintro ⟨w, hw, he⟩
      change ‖(w : ℂ)‖ ≤ r at hw
      exact (not_le_of_gt hr) ((hφ i).injective he ▸ hw)
    · exact Eventually.of_forall fun r h => hi (image_subset_range _ _ h)
  obtain ⟨δ, hδ, hSmall⟩ := Metric.eventually_nhds_iff_ball.1 (Filter.eventually_all.2 hLocal)
  refine ⟨min δ 1, lt_min hδ zero_lt_one, min_le_right _ _, ?_⟩
  intro r hr
  rw [(interior_frontier_core_of_punctured_caps φ hφ hsep (fun _ => r)
    (fun _ => hr.1) (fun _ => hr.2.trans_le (min_le_right _ _))).1]
  have hBall : r ∈ ball (0 : ℝ) δ :=
    mem_ball_zero_iff.2 (by rw [Real.norm_of_nonneg hr.1.le]; exact hr.2.trans_le (min_le_left _ _))
  exact fun h => let ⟨i, hi⟩ := mem_iUnion.1 h; hSmall r hBall i hi

end Thurston

