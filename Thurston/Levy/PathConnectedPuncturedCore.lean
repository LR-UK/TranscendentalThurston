module

public import Thurston.Levy.PuncturedCapRadialRetraction

@[expose] public section

/-! # Connected compact bordered cores of filled finite covers -/

open Set Filter Function Metric Topology TauCeti
noncomputable section
namespace Thurston

local notation "𝔻*" => Set.Elem (ball (0 : ℂ) 1 \ {0})

/-- Deleting smaller disjoint punctured discs from a connected
cover leaves a compact path-connected core. The radial maps in
the cap charts paste to a retraction onto that core. -/
theorem isCompact_isPathConnected_core_of_punctured_caps
    {X J : Type*} [TopologicalSpace X] [PathConnectedSpace X] [Finite J]
    (φ : J → 𝔻* → X) (hφ : ∀ j, IsOpenEmbedding (φ j))
    (hsep : Pairwise (Disjoint on fun j => range (φ j)))
    [T2Space (PunctureFilling φ)] [CompactSpace (PunctureFilling φ)]
    (r : J → ℝ) (hr : ∀ j, 0 < r j) (hr₁ : ∀ j, r j < 1)
    {s : ℝ} (hs : 0 < s) (hsr : ∀ j, s ≤ r j) :
    let K := (⋃ j, φ j '' {z : 𝔻* | ‖(z : ℂ)‖ < r j})ᶜ
    IsCompact K ∧ IsPathConnected K := by
  classical
  intro K
  have hClosed : IsClosed K :=
    (isOpen_iUnion (fun j => (hφ j).isOpenMap _ (isOpen_lt continuous_subtype_val.norm continuous_const))).isClosed_compl
  have hCompact : IsCompact K := (isCompact_punctured_core_of_compact_filling φ hφ hs).of_isClosed_subset
    hClosed (by
      apply compl_subset_compl.2
      exact iUnion_mono fun j => image_mono fun z hz => hz.trans_le (hsr j))
  let D (j : J) := range (φ j)
  let e (j : J) : 𝔻* ≃ₜ D j := (hφ j).isEmbedding.toHomeomorph
  let rad (j : J) := puncturedDiscRadialRetraction (hr j) (hr₁ j)
  let f (x : X) : X :=
    if hx : ∃ j, x ∈ D j then
      φ hx.choose (rad hx.choose ((e hx.choose).symm ⟨x, hx.choose_spec⟩))
    else x
  have hUnique {i j : J} {x : X} (hi : x ∈ D i) (hj : x ∈ D j) : i = j := by
    by_contra h
    exact Set.disjoint_left.1 (hsep h) hi hj
  have hf (j : J) (x : D j) : f x = φ j (rad j ((e j).symm x)) := by
    have hx : ∃ j, (x : X) ∈ D j := ⟨j, x.2⟩
    simp only [f, dite_eq_left hx]
    have hh (i : J) (hi : (x : X) ∈ D i) :
        φ i (rad i ((e i).symm ⟨x, hi⟩)) = φ j (rad j ((e j).symm x)) := by
      obtain rfl : i = j := hUnique hi x.2
      rfl
    exact hh hx.choose hx.choose_spec
  have hfImage (j : J) (z : 𝔻*) : f (φ j z) = φ j (rad j z) := by
    have h : (⟨φ j z, mem_range_self z⟩ : D j) = e j z := rfl
    rw [hf j ⟨φ j z, mem_range_self z⟩, h, (e j).symm_apply_apply]
  have hfK (x : X) : f x ∈ K := by
    change f x ∉ ⋃ j, φ j '' {z : 𝔻* | ‖(z : ℂ)‖ < r j}
    by_cases hx : ∃ j, x ∈ D j
    · obtain ⟨j, z, rfl⟩ := hx
      rw [hfImage]
      intro h
      obtain ⟨i, y, hy, he⟩ := mem_iUnion.1 h
      have hji : j = i := hUnique (mem_range_self _) ⟨y, he⟩
      subst i
      have hzy : y = rad j z := (hφ j).injective he
      rw [hzy] at hy
      change ‖(puncturedDiscRadialRetraction (hr j) (hr₁ j) z : ℂ)‖ < r j at hy
      rw [norm_puncturedDiscRadialRetraction] at hy
      exact (not_lt_of_ge (le_max_left _ _)) hy
    · rw [show f x = x by simp [f, hx]]
      intro h
      obtain ⟨i, y, -, hy⟩ := mem_iUnion.1 h
      exact hx ⟨i, y, hy⟩
  let L := (⋃ j, φ j '' {z : 𝔻* | ‖(z : ℂ)‖ ≤ r j})ᶜ
  have hL : IsOpen L :=
    (isClosed_iUnion_of_finite (fun j => isClosed_small_punctured_cap φ j (hr₁ j))).isOpen_compl
  have hId (x : X) (hx : x ∈ K) : f x = x := by
    by_cases h : ∃ j, x ∈ D j
    · obtain ⟨j, z, rfl⟩ := h
      have hz : r j ≤ ‖(z : ℂ)‖ := le_of_not_gt fun hz =>
        hx (mem_iUnion.2 ⟨j, mem_image_of_mem _ hz⟩)
      rw [hfImage, puncturedDiscRadialRetraction_eq_self (hr j) (hr₁ j) z hz]
    · simp [f, h]
  have hCont (j : J) : ContinuousOn f (D j) := by
    apply continuousOn_iff_continuous_domRestrict.2
    exact ((hφ j).continuous.comp ((rad j).continuous.comp (e j).symm.continuous)).congr
      fun x => (hf j x).symm
  have hfcont : Continuous f := by
    apply continuous_iff_continuousAt.2
    intro x
    by_cases hx : ∃ j, x ∈ D j
    · obtain ⟨j, hj⟩ := hx
      exact (hCont j).continuousAt ((hφ j).isOpen_range.mem_nhds hj)
    · have hxL : x ∈ L := fun hn => by
        obtain ⟨j, z, -, hz⟩ := mem_iUnion.1 hn
        exact hx ⟨j, z, hz⟩
      have h : f =ᶠ[𝓝 x] id := by
        filter_upwards [hL.mem_nhds hxL] with y hy
        apply hId y
        intro hn
        obtain ⟨j, z, hz, he⟩ := mem_iUnion.1 hn
        have hz' : ‖(z : ℂ)‖ ≤ r j := (show ‖(z : ℂ)‖ < r j from hz).le
        exact hy (mem_iUnion.2 ⟨j, z, hz', he⟩)
      exact continuousAt_id.congr h.symm
  have hRange : range f = K := by
    exact subset_antisymm (range_subset_iff.2 hfK) (fun x hx => ⟨x, hId x hx⟩)
  exact ⟨hCompact, hRange ▸ isPathConnected_range hfcont⟩

end Thurston
