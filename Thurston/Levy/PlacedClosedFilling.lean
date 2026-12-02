module

public import Thurston.Levy.ClosedFillingPuncturedCore

@[expose] public section

/-! # The placed compact core and its abstract filled surface -/

open Set Function Metric Topology TauCeti
noncomputable section
namespace Thurston

local notation "𝔻*" => Set.Elem (ball (0 : ℂ) 1 \ {0})

/-- Produce the compatible abstract filling and marked bordered core
used to test whether a placed limiting cover fits in a marked disc. -/
theorem exists_filling_and_collaredCore_of_stable_placement
    {B X I : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [PathConnectedSpace B]
    [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [Finite I]
    (φ : I → 𝔻* → B) (hφ : ∀ i, IsOpenEmbedding (φ i))
    (hsep : Pairwise (Disjoint on fun i => range (φ i)))
    [T2Space (PunctureFilling φ)] [CompactSpace (PunctureFilling φ)]
    (t r : I → ℝ) (ht : ∀ i, 0 < t i) (hr₁ : ∀ i, r i < 1) (htr : ∀ i, t i < r i)
    {s : ℝ} (hs : 0 < s) (hsr : ∀ i, s ≤ r i)
    (A : Finset X) :
    let K := (⋃ i, φ i '' {z : 𝔻* | ‖(z : ℂ)‖ < r i})ᶜ
    let L := (⋃ i, φ i '' {z : 𝔻* | ‖(z : ℂ)‖ < t i})ᶜ
    ∀ (J : C(L, X)), Injective J → (∀ z, J z ∉ A) →
      let C := J '' ((Subtype.val : L → B) ⁻¹' K)
      ∃ (core : CollaredBorderedCore (I := I) A C)
        (T : Set (PunctureFilling φ)) (F : ClosedDiscFilling I (PunctureFilling φ) T)
        (H : T ≃ₜ C),
        IsCompact C ∧
        (∀ x ∈ frontier C, ∀ U ∈ 𝓝 x, ∃ W ∈ 𝓝 x, W ⊆ U ∧ IsPreconnected (W \ C)) ∧
        (∀ i (x : T), (x : PunctureFilling φ) ∈ F.boundary i ↔
          (H x : X) ∈ range (fun z => (core.boundary i z : X))) ∧
        (∀ i z, (core.boundary i z : X) = J ⟨φ i (puncturedCapCircle
          ((ht i).trans (htr i)) (hr₁ i) z),
          interior_subset (punctured_core_subset_interior_of_smaller_radii φ hφ hsep ht hr₁ htr
            (puncturedCapCircle_mem_core φ (fun j => (hφ j).injective) hsep r
              (fun j => (ht j).trans (htr j)) hr₁ i z))⟩) := by
  intro K L J hJ hA C
  have hr (i : I) : 0 < r i := (ht i).trans (htr i)
  have hsub : K ⊆ L :=
    (punctured_core_subset_interior_of_smaller_radii φ hφ hsep ht hr₁ htr).trans interior_subset
  obtain ⟨core, hBoundary, hSide⟩ :=
    exists_collaredBorderedCore_of_placed_punctured_core φ hφ hsep t r ht hr₁ htr hs hsr A J hJ hA
  obtain ⟨T, F, E, -, hMatch⟩ :=
    exists_closed_filling_of_punctured_core φ hφ hsep r hr hr₁
  let J' (x : K) := J ⟨x, hsub x.2⟩
  have hC : IsCompact K :=
    (isCompact_isPathConnected_core_of_punctured_caps φ hφ hsep r hr hr₁ hs hsr).1
  have : CompactSpace K := isCompact_iff_compactSpace.1 hC
  have hJ' : Continuous J' := J.continuous.comp (continuous_subtype_val.subtype_mk _)
  have hJi : Injective J' := fun x y he =>
    Subtype.ext (congrArg (Subtype.val : L → B) (hJ he))
  have hJrange : range J' = C := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨⟨x, hsub x.2⟩, x.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  let U : K ≃ₜ C := (hJ'.isClosedEmbedding hJi).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr hJrange)
  let H := E.symm.trans U
  refine ⟨core, T, F, H, ?_, hSide, ?_, hBoundary⟩
  · rw [← hJrange]
    exact isCompact_range hJ'
  · intro i y
    let x := E.symm y
    have hey : E x = y := E.apply_symm_apply y
    rw [← hey, hMatch i x]
    have hH : (H (E x) : X) = J' x := by
      change (U (E.symm (E x)) : X) = J' x
      rw [E.symm_apply_apply]
      rfl
    rw [hH]
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨z, (hBoundary i z).trans ?_⟩
      exact congrArg J (Subtype.ext hz)
    · rintro ⟨z, hz⟩
      have hZ := hBoundary i z
      exact ⟨z, congrArg (Subtype.val : L → B) (hJ (hZ.symm.trans hz))⟩

end Thurston
