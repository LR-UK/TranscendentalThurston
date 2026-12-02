module

public import Thurston.Levy.PuncturedCoreBoundary
public import Thurston.Levy.PathConnectedPuncturedCore

@[expose] public section

/-! # The interiors of the compact punctured cap cuts are path connected -/

open Set Function Metric Topology TauCeti
noncomputable section
namespace Thurston

local notation "𝔻*" => Set.Elem (ball (0 : ℂ) 1 \ {0})

/-- Two points in the interior lie in a slightly smaller compact
core; the larger cap radii can be chosen as close to the originals
as necessary. The compact core retraction then joins the points. -/
theorem isPathConnected_interior_core_of_punctured_caps
    {X J : Type*} [TopologicalSpace X] [PathConnectedSpace X] [Finite J]
    (φ : J → 𝔻* → X) (hφ : ∀ j, IsOpenEmbedding (φ j))
    (hsep : Pairwise (Disjoint on fun j => range (φ j)))
    [T2Space (PunctureFilling φ)] [CompactSpace (PunctureFilling φ)]
    (r : J → ℝ) (hr : ∀ j, 0 < r j) (hr₁ : ∀ j, r j < 1)
    {s : ℝ} (hs : 0 < s) (hsr : ∀ j, s ≤ r j) :
    IsPathConnected (interior (⋃ j, φ j '' {z : 𝔻* | ‖(z : ℂ)‖ < r j})ᶜ) := by
  classical
  let K := (⋃ j, φ j '' {z : 𝔻* | ‖(z : ℂ)‖ < r j})ᶜ
  have hK : interior K = (⋃ j, φ j '' {z : 𝔻* | ‖(z : ℂ)‖ ≤ r j})ᶜ :=
    (interior_frontier_core_of_punctured_caps φ hφ hsep r hr hr₁).1
  let cut (t : J → ℝ) := (⋃ j, φ j '' {z : 𝔻* | ‖(z : ℂ)‖ < t j})ᶜ
  have hsub (t : J → ℝ) (ht : ∀ j, r j < t j) : cut t ⊆ interior K := by
    rw [hK]
    apply compl_subset_compl.2
    exact iUnion_mono fun j => image_mono fun z hz => (show ‖(z : ℂ)‖ ≤ r j from hz).trans_lt (ht j)
  have hconn (t : J → ℝ) (ht : ∀ j, r j < t j) (ht₁ : ∀ j, t j < 1) : IsPathConnected (cut t) :=
    (isCompact_isPathConnected_core_of_punctured_caps φ hφ hsep t
      (fun j => (hr j).trans (ht j)) ht₁ hs (fun j => (hsr j).trans (ht j).le)).2
  let t₀ (j : J) := (r j + 1) / 2
  have ht₀ (j : J) : r j < t₀ j := by dsimp [t₀]; linarith [hr₁ j]
  have ht₀' (j : J) : t₀ j < 1 := by dsimp [t₀]; linarith [hr₁ j]
  obtain ⟨x, hx⟩ := (hconn t₀ ht₀ ht₀').nonempty
  have hx' := hsub t₀ ht₀ hx
  have hChoice (a : X) (ha : a ∈ interior K) (j : J) :
      ∃ t : ℝ, r j < t ∧ t < 1 ∧ a ∉ φ j '' {z : 𝔻* | ‖(z : ℂ)‖ < t} := by
    rw [hK] at ha
    by_cases h : a ∈ range (φ j)
    · obtain ⟨z, rfl⟩ := h
      have hz : r j < ‖(z : ℂ)‖ := by
        by_contra! hn
        exact ha (mem_iUnion.2 ⟨j, mem_image_of_mem _ hn⟩)
      have hz₁ : ‖(z : ℂ)‖ < 1 := mem_ball_zero_iff.1 z.2.1
      let t := (r j + ‖(z : ℂ)‖) / 2
      have ht : t < ‖(z : ℂ)‖ := by dsimp [t]; linarith
      refine ⟨t, by dsimp [t]; linarith, ht.trans hz₁, ?_⟩
      rintro ⟨w, hw, he⟩
      have he' : w = z := (hφ j).injective he
      exact (not_lt_of_ge ht.le) (he' ▸ hw : ‖(z : ℂ)‖ < t)
    · exact ⟨t₀ j, ht₀ j, ht₀' j, fun ha => h (image_subset_range _ _ ha)⟩
  refine ⟨x, hx', fun y hy => ?_⟩
  choose tx htx htx₁ hxT using hChoice x hx'
  choose ty hty hty₁ hyT using hChoice y hy
  let t (j : J) := min (tx j) (ty j)
  have ht (j : J) : r j < t j := lt_min (htx j) (hty j)
  have ht₁ (j : J) : t j < 1 := (min_le_left _ _).trans_lt (htx₁ j)
  have hxCut : x ∈ cut t := by
    intro h
    obtain ⟨j, z, hz, he⟩ := mem_iUnion.1 h
    exact hxT j ⟨z, (show ‖(z : ℂ)‖ < t j from hz).trans_le (min_le_left _ _), he⟩
  have hyCut : y ∈ cut t := by
    intro h
    obtain ⟨j, z, hz, he⟩ := mem_iUnion.1 h
    exact hyT j ⟨z, (show ‖(z : ℂ)‖ < t j from hz).trans_le (min_le_right _ _), he⟩
  exact ((hconn t ht ht₁).joinedIn x hxCut y hyCut).mono (hsub t ht)

end Thurston
