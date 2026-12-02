module

public import Thurston.Levy.BorderedCoreCapping
public import Thurston.Levy.PuncturedCoreInteriorConnected
public import Thurston.Levy.PuncturedCoreCollar
public import Thurston.Levy.PuncturedCapCircle
public import Thurston.Topology.SurfaceInvarianceOfDomain

@[expose] public section

/-! # Transfer of the cut stable core to the original marked surface -/

open Set Filter Function Metric Topology TauCeti LiZhongQC
noncomputable section
namespace Thurston

local notation "𝔻*" => Set.Elem (ball (0 : ℂ) 1 \ {0})

/-- The radius parametrization has exactly the indicated punctured
cap circle as its image. -/
theorem range_puncturedCapCircle {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) :
    range (puncturedCapCircle hr hr₁) = {z : 𝔻* | ‖(z : ℂ)‖ = r} := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    exact norm_puncturedCapCircle hr hr₁ w
  · intro hz
    change ‖(z : ℂ)‖ = r at hz
    let w : Circle := ⟨(z : ℂ) / (r : ℂ), by
      change (z : ℂ) / (r : ℂ) ∈ sphere (0 : ℂ) 1
      rw [mem_sphere_zero_iff_norm, norm_div, hz,
        Complex.norm_real, Real.norm_of_nonneg hr.le]
      exact div_self hr.ne'⟩
    refine ⟨w, Subtype.ext ?_⟩
    rw [coe_puncturedCapCircle]
    change (r : ℂ) * ((z : ℂ) / (r : ℂ)) = (z : ℂ)
    rw [mul_comm (r : ℂ)]
    exact div_mul_cancel₀ _ (by exact_mod_cast hr.ne')

/-- A placement defined on a larger compact cut gives a collared
bordered core in the original marked surface. -/
theorem exists_collaredBorderedCore_of_placed_punctured_core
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
    ∃ core : CollaredBorderedCore (I := I) A (J '' ((Subtype.val : L → B) ⁻¹' K)),
      (∀ i z, (core.boundary i z : X) = J ⟨φ i (puncturedCapCircle
        ((ht i).trans (htr i)) (hr₁ i) z),
        interior_subset (punctured_core_subset_interior_of_smaller_radii φ hφ hsep ht hr₁ htr
          (puncturedCapCircle_mem_core φ (fun j => (hφ j).injective) hsep r
            (fun j => (ht j).trans (htr j)) hr₁ i z))⟩) ∧
      ∀ x ∈ frontier (J '' ((Subtype.val : L → B) ⁻¹' K)), ∀ T ∈ 𝓝 x,
        ∃ W ∈ 𝓝 x, W ⊆ T ∧ IsPreconnected (W \ (J '' ((Subtype.val : L → B) ⁻¹' K))) := by
  intro K L J hJ hMarks
  let U := interior L
  let v : U → B := Subtype.val
  let F (x : U) := J ⟨x, interior_subset x.2⟩
  let K₀ : Set U := v ⁻¹' K
  let C : Set X := F '' K₀
  have hU : IsOpen U := isOpen_interior
  have hsub : K ⊆ U := punctured_core_subset_interior_of_smaller_radii φ hφ hsep ht hr₁ htr
  have hv : IsOpenMap v := hU.isOpenMap_subtype_val
  have hvc : Continuous v := continuous_subtype_val
  have hF : IsOpenEmbedding F := isOpenEmbedding_compactPlacement_restrict hU interior_subset J hJ
  have hCeq : C = J '' ((Subtype.val : L → B) ⁻¹' K) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, interior_subset z.2⟩, hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hsub hz⟩, hz, rfl⟩
  have hr (i : I) : 0 < r i := (ht i).trans (htr i)
  have hKc : IsCompact K :=
    (isCompact_isPathConnected_core_of_punctured_caps φ hφ hsep r hr hr₁ hs hsr).1
  have hK₀ : IsCompact K₀ :=
    IsEmbedding.subtypeVal.isCompact_preimage' hKc (by simpa [Subtype.range_coe] using hsub)
  have hC : IsClosed C := (hK₀.image hF.continuous).isClosed
  have hPre : F ⁻¹' C = K₀ := Set.preimage_image_eq _ hF.injective
  have hInt : interior C = F '' (v ⁻¹' interior K) := by
    have he := hF.isOpenMap.preimage_interior_eq_interior_preimage hF.continuous (s := C)
    rw [hPre, ← hv.preimage_interior_eq_interior_preimage hvc] at he
    rw [← he, image_preimage_eq_of_subset]
    exact interior_subset.trans (image_subset_range _ _)
  have hFr : frontier C = F '' (v ⁻¹' frontier K) := by
    have he := hF.isOpenMap.preimage_frontier_eq_frontier_preimage hF.continuous (s := C)
    rw [hPre, ← hv.preimage_frontier_eq_frontier_preimage hvc] at he
    rw [← he, image_preimage_eq_of_subset]
    exact (frontier_subset_closure.trans hC.closure_eq.subset).trans (image_subset_range _ _)
  have hIntPC : IsPathConnected (v ⁻¹' interior K) := by
    apply (IsEmbedding.subtypeVal.isInducing.isPathConnected_iff).2
    change IsPathConnected (v '' (v ⁻¹' interior K))
    rw [image_preimage_eq_of_subset]
    · exact isPathConnected_interior_core_of_punctured_caps φ hφ hsep r hr hr₁ hs hsr
    · exact (interior_subset.trans hsub).trans (by rw [Subtype.range_coe])
  let β (i : I) := (⟨φ i, (hφ i).continuous⟩ : C(𝔻*, B)).comp
    (puncturedCapCircle (hr i) (hr₁ i))
  have hβK (i : I) (z : Circle) : β i z ∈ K :=
    puncturedCapCircle_mem_core φ (fun j => (hφ j).injective) hsep r hr hr₁ i z
  let γ (i : I) (z : Circle) : U := ⟨β i z, hsub (hβK i z)⟩
  have hRange (i : I) : range (β i) = φ i '' {z : 𝔻* | ‖(z : ℂ)‖ = r i} := by
    change range (φ i ∘ puncturedCapCircle (hr i) (hr₁ i)) = _
    rw [range_comp, range_puncturedCapCircle]
  have hRanges (i : I) : range (F ∘ γ i) = F '' (v ⁻¹' range (β i)) := by
    rw [range_comp]
    congr 1
    ext z
    exact ⟨fun ⟨w, hw⟩ => ⟨w, congrArg (Subtype.val : U → B) hw⟩,
      fun ⟨w, hw⟩ => ⟨w, Subtype.ext hw⟩⟩
  let δ (i : I) : C(Circle, puncturedOpens A) :=
    ⟨fun z => ⟨F (γ i z), hMarks _⟩,
      (hF.continuous.comp ((β i).continuous.subtype_mk _)).subtype_mk _⟩
  have hClosed : K ⊆ closure (interior K) :=
    punctured_core_subset_closure_interior φ hφ hsep r hr hr₁
  have hSides (i : I) (z : Circle) (T : Set X) (hT : T ∈ 𝓝 (F (γ i z))) :
      ∃ W ∈ 𝓝 (F (γ i z)), W ⊆ T ∧ IsPreconnected (W \ C) := by
    have hβ : β i z ∈ φ i '' {w : 𝔻* | ‖(w : ℂ)‖ = r i} := hRange i ▸ mem_range_self z
    have hvE := hU.isOpenEmbedding_subtypeVal
    let T' := v '' (F ⁻¹' T)
    have hT' : T' ∈ 𝓝 (β i z) := by
      change T' ∈ 𝓝 (v (γ i z))
      rw [← hvE.map_nhds_eq (γ i z)]
      exact image_mem_map (hF.continuous.continuousAt.preimage_mem_nhds hT)
    obtain ⟨W, hWo, hz, hWU, hWT, hW⟩ :=
      exists_preconnected_exterior_in_larger_punctured_core φ hφ hsep ht hr₁ htr i hβ T' hT'
    let W₀ := v ⁻¹' W
    have hopen := hF.isOpenMap W₀ (hWo.preimage hvc)
    refine ⟨F '' W₀, hopen.mem_nhds ⟨γ i z, hz, rfl⟩, ?_, ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨y, hy, he⟩ := hWT hw
      exact (Subtype.ext he : y = w) ▸ hy
    · change IsPreconnected (F '' W₀ \ F '' K₀)
      rw [← image_sdiff hF.injective, ← preimage_sdiff]
      apply IsPreconnected.image _ _ hF.continuous.continuousOn
      apply IsInducing.subtypeVal.isPreconnected_image.1
      change IsPreconnected (v '' (v ⁻¹' (W \ K)))
      rw [image_preimage_eq_of_subset]
      · exact hW
      · exact sdiff_subset.trans (by rw [Subtype.range_coe]; exact hWU)
  have hFrontier : frontier C = ⋃ i, range (fun z => (δ i z : X)) := by
    rw [hFr, (interior_frontier_core_of_punctured_caps φ hφ hsep r hr hr₁).2,
      preimage_iUnion, image_iUnion]
    apply iUnion_congr
    intro i
    change _ = range (F ∘ γ i)
    rw [hRanges, hRange]
  have hStrong : ∀ x ∈ frontier C, ∀ T ∈ 𝓝 x,
      ∃ W ∈ 𝓝 x, W ⊆ T ∧ IsPreconnected (W \ C) := by
    intro x hx T hT
    rw [hFrontier] at hx
    obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hx
    exact hSides i z T hT
  suffices ∃ core : CollaredBorderedCore (I := I) A C, core.boundary = δ by
    obtain ⟨core, he⟩ := this
    rw [← hCeq]
    exact ⟨core, (fun i z => by rw [he]; rfl), hStrong⟩
  refine ⟨⟨hC, ?_, ?_, ?_, δ, ?_, ?_, ?_, ?_⟩, rfl⟩
  · rw [hInt]
    exact hIntPC.image hF.continuous
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := hy
    rw [← mem_preimage, hF.isOpenMap.preimage_closure_eq_closure_preimage hF.continuous,
      hInt, Set.preimage_image_eq _ hF.injective,
      ← hv.preimage_closure_eq_closure_preimage hvc]
    exact hClosed hz
  · rintro _ ⟨z, _, rfl⟩
    exact hMarks _
  · intro i z w h
    exact puncturedCapCircle_injective (hr i) (hr₁ i)
      ((hφ i).injective (congrArg (Subtype.val : U → B)
        (hF.injective (congrArg (Subtype.val : puncturedOpens A → X) h))))
  · exact hFrontier
  · intro i j hij
    apply Set.disjoint_left.2
    rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    have he : F (γ j w) = F (γ i z) := hw
    have he' := congrArg (Subtype.val : U → B) (hF.injective he)
    exact Set.disjoint_left.1 (hsep hij) (mem_range_self (puncturedCapCircle (hr i) (hr₁ i) z))
      ⟨puncturedCapCircle (hr j) (hr₁ j) w, he'⟩
  · intro i y hy
    obtain ⟨z, rfl⟩ := hy
    obtain ⟨W, hW, -, hSide⟩ := hSides i z univ univ_mem
    exact ⟨W, hW, hSide⟩

end Thurston
