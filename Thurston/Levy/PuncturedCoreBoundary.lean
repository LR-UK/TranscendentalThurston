module

public import Thurston.Levy.PuncturedCapRadialRetraction

@[expose] public section

/-! # The frontier and interior of the finite punctured cap cut -/

open Set Function Metric Topology TauCeti
noncomputable section
namespace Thurston

local notation "𝔻*" => Set.Elem (ball (0 : ℂ) 1 \ {0})

/-- A small open cap has closure equal to the corresponding closed
punctured cap in the original surface. -/
theorem closure_image_small_punctured_cap
    {X J : Type*} [TopologicalSpace X]
    (φ : J → 𝔻* → X) (hφ : ∀ j, IsOpenEmbedding (φ j))
    [T2Space (PunctureFilling φ)] (j : J) {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) :
    closure (φ j '' {z : 𝔻* | ‖(z : ℂ)‖ < r}) =
      φ j '' {z : 𝔻* | ‖(z : ℂ)‖ ≤ r} := by
  let a : 𝔻* → ℂ := Subtype.val
  have ha : IsOpenMap a := (isOpen_ball.sdiff isClosed_singleton).isOpenMap_subtype_val
  have hC : closure (a ⁻¹' ball (0 : ℂ) r) = a ⁻¹' closedBall (0 : ℂ) r := by
    rw [← ha.preimage_closure_eq_closure_preimage continuous_subtype_val, closure_ball _ hr.ne']
  have hC' : closure {z : 𝔻* | ‖(z : ℂ)‖ < r} = {z : 𝔻* | ‖(z : ℂ)‖ ≤ r} := by
    have hB : a ⁻¹' ball (0 : ℂ) r = {z : 𝔻* | ‖(z : ℂ)‖ < r} := by
      apply Set.ext
      intro z
      exact mem_ball_zero_iff
    have hCB : a ⁻¹' closedBall (0 : ℂ) r = {z : 𝔻* | ‖(z : ℂ)‖ ≤ r} := by
      apply Set.ext
      intro z
      change dist (z : ℂ) 0 ≤ r ↔ ‖(z : ℂ)‖ ≤ r
      rw [dist_zero_right]
    rwa [hB, hCB] at hC
  apply subset_antisymm
  · have hSub : {z : 𝔻* | ‖(z : ℂ)‖ < r} ⊆ {z : 𝔻* | ‖(z : ℂ)‖ ≤ r} :=
      fun z hz => (show ‖(z : ℂ)‖ < r from hz).le
    exact closure_minimal (image_mono hSub) (isClosed_small_punctured_cap φ j hr₁)
  · rw [← hC']
    exact image_closure_subset_closure_image (hφ j).continuous

/-- The exact frontier of the core is the union of the cut circles.
Its interior is the complement of the closed punctured caps. -/
theorem interior_frontier_core_of_punctured_caps
    {X J : Type*} [TopologicalSpace X] [Finite J]
    (φ : J → 𝔻* → X) (hφ : ∀ j, IsOpenEmbedding (φ j))
    (hsep : Pairwise (Disjoint on fun j => range (φ j)))
    [T2Space (PunctureFilling φ)]
    (r : J → ℝ) (hr : ∀ j, 0 < r j) (hr₁ : ∀ j, r j < 1) :
    let D (j : J) := φ j '' {z : 𝔻* | ‖(z : ℂ)‖ < r j}
    let K := (⋃ j, D j)ᶜ
    interior K = (⋃ j, φ j '' {z : 𝔻* | ‖(z : ℂ)‖ ≤ r j})ᶜ ∧
      frontier K = ⋃ j, φ j '' {z : 𝔻* | ‖(z : ℂ)‖ = r j} := by
  intro D K
  have hOpen : IsOpen (⋃ j, D j) := isOpen_iUnion fun j =>
    (hφ j).isOpenMap _ (isOpen_lt continuous_subtype_val.norm continuous_const)
  have hC : closure (⋃ j, D j) = ⋃ j, φ j '' {z : 𝔻* | ‖(z : ℂ)‖ ≤ r j} := by
    rw [closure_iUnion_of_finite]
    apply iUnion_congr
    intro j
    exact closure_image_small_punctured_cap φ hφ j (hr j) (hr₁ j)
  refine ⟨by change interior ((⋃ j, D j)ᶜ) = _; rw [interior_compl, hC], ?_⟩
  change frontier ((⋃ j, D j)ᶜ) = _
  rw [frontier_compl, frontier, hOpen.interior_eq, hC]
  ext x
  constructor
  · rintro ⟨hcl, ho⟩
    obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.1 hcl
    have hz' : ¬ ‖(z : ℂ)‖ < r j := fun h => ho (mem_iUnion.2 ⟨j, mem_image_of_mem _ h⟩)
    exact mem_iUnion.2 ⟨j, z, le_antisymm hz (le_of_not_gt hz'), rfl⟩
  · intro hx
    obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.1 hx
    have hz' : ‖(z : ℂ)‖ = r j := hz
    refine ⟨mem_iUnion.2 ⟨j, z, hz'.le, rfl⟩, ?_⟩
    intro h
    obtain ⟨i, w, hw, he⟩ := mem_iUnion.1 h
    by_cases hi : j = i
    · subst i
      have hwz : w = z := (hφ j).injective he
      have hw' : ‖(w : ℂ)‖ < r j := hw
      rw [hwz, hz'] at hw'
      exact (lt_irrefl _) hw'
    · exact Set.disjoint_left.1 (hsep hi) (mem_range_self z) ⟨w, he⟩

end Thurston
