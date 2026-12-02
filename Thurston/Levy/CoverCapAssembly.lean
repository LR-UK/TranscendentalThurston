module

public import Thurston.Levy.PuncturedCoverComponents
public import Thurston.Levy.CompactFilledCover
public import TauCeti.Topology.Covering.Proper

@[expose] public section

/-! # Complete finite conformal cap charts for a limiting cover -/

open Set Function Metric Topology TauCeti
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

local notation "𝔻*" => Set.Elem (ball (0 : ℂ) 1 \ {0})

universe u v w

/-- A finite holomorphic covering over a punctured compact surface has a
complete, finite system of conformal power charts above its given caps.
Filling all those ends produces a compact source surface. -/
theorem exists_compact_filled_cover_power_charts
    {E : Type u} {X : Type v} {J : Type w} [Finite J]
    [TopologicalSpace E] [ChartedSpace ℂ E] [IsManifold 𝓘(ℂ) ω E]
    [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    {p : E → X} (hp : IsCoveringMap p) (hfin : ∀ x, (p ⁻¹' {x}).Finite)
    (hhol : ∀ x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) p x)
    (ψ : J → 𝔻* → X) (hψ : ∀ j, IsOpenEmbedding (ψ j))
    (hsep : Pairwise fun j k => Disjoint (range (ψ j)) (range (ψ k)))
    [CompactSpace (PunctureFilling ψ)]
    (η : J → X → ℂ) (hη : ∀ j z, η j (ψ j z) = (z : ℂ))
    (hηhol : ∀ j x, x ∈ range (ψ j) → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (η j) x) :
    ∃ (I : Type (max u w)) (φ : I → 𝔻* → E) (κ : I → J)
      (d : I → ℕ) (hd : ∀ i, 0 < d i),
      Finite I ∧
      (∀ i, IsOpenEmbedding (φ i)) ∧
      Pairwise (fun i l => Disjoint (range (φ i)) (range (φ l))) ∧
      (∀ i z, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z : unitDiscPuncturedOpen => φ i z) z) ∧
      (∀ i z, p (φ i z) = ψ (κ i) (puncturedDiscPow (hd i).ne' z)) ∧
      (∀ x, p x ∈ ⋃ j, range (ψ j) → ∃ i, x ∈ range (φ i)) ∧
      CompactSpace (PunctureFilling φ) := by
  let U (j : J) : TopologicalSpace.Opens E :=
    ⟨p ⁻¹' range (ψ j), (hψ j).isOpen_range.preimage hp.continuous⟩
  let e (j : J) : unitDiscPuncturedOpen ≃ₜ range (ψ j) := (hψ j).isEmbedding.toHomeomorph
  let pr (j : J) : U j → range (ψ j) := (range (ψ j)).restrictPreimage p
  let pU (j : J) : U j → unitDiscPuncturedOpen := (e j).symm ∘ pr j
  have hPU (j : J) : IsCoveringMap (pU j) :=
    (hp.restrictPreimage (range (ψ j))).homeomorph_comp (e j).symm
  have hproj (j : J) (x : U j) : ψ j (pU j x) = p x :=
    congrArg Subtype.val ((e j).apply_symm_apply (pr j x))
  have hfinU (j : J) (z : unitDiscPuncturedOpen) : ((pU j) ⁻¹' {z}).Finite := by
    letI : Finite (p ⁻¹' {ψ j z}) := (hfin (ψ j z)).to_subtype
    have hmap (x : (pU j) ⁻¹' {z}) : p (x : U j) = ψ j z := by
      rw [← hproj j (x : U j), show pU j (x : U j) = z from x.2]
    apply Finite.of_injective (fun x : (pU j) ⁻¹' {z} => (⟨(x : U j), hmap x⟩ : p ⁻¹' {ψ j z}))
    intro x y he
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun a : p ⁻¹' {ψ j z} => (a : E)) he
  have hholU (j : J) (x : U j) :
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (Subtype.val ∘ pU j : U j → ℂ) x := by
    have he : (Subtype.val ∘ pU j : U j → ℂ) =
        η j ∘ p ∘ (Subtype.val : U j → E) := by
      funext y
      change (pU j y : ℂ) = η j (p y)
      exact (hη j (show 𝔻* from pU j y)).symm.trans (congrArg (η j) (hproj j y))
    rw [he]
    exact (hηhol j _ x.2).comp x ((hhol x).comp x
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero))
  let z₀ : unitDiscPuncturedOpen := puncturedDiscBasepoint
  have hmodels j := exists_conformal_component_power_charts (hPU j) (hfinU j) (hholU j) z₀
  letI hfU (j : J) : Finite (ConnectedComponents (U j)) := (hmodels j).1
  choose F d hd hopen hdiff hpow hrange using fun j => (hmodels j).2
  let I := (j : J) × ConnectedComponents (U j)
  let φ (i : I) : 𝔻* → E := Subtype.val ∘ F i.1 i.2
  let κ (i : I) : J := i.1
  let d' (i : I) : ℕ := d i.1 i.2
  have hd' (i : I) : 0 < d' i := hd i.1 i.2
  have hφ (i : I) : IsOpenEmbedding (φ i) :=
    (U i.1).isOpen.isOpenEmbedding_subtypeVal.comp (hopen i.1 i.2)
  have hfd (i : I) (z : unitDiscPuncturedOpen) :
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z : unitDiscPuncturedOpen => φ i z) z :=
    ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero).comp z (hdiff i.1 i.2 z)
  have hpwr (i : I) (z : unitDiscPuncturedOpen) :
      p (φ i z) = ψ (κ i) (puncturedDiscPow (hd' i).ne' z) := by
    exact (hproj i.1 (F i.1 i.2 z)).symm.trans (congrArg (ψ i.1) (hpow i.1 i.2 z))
  have hcover (x : E) (hx : p x ∈ ⋃ j, range (ψ j)) : ∃ i, x ∈ range (φ i) := by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    let v : U j := ⟨x, hj⟩
    have hv : v ∈ range (F j (ConnectedComponents.mk v)) := by
      rw [hrange]
      exact mem_preimage.2 (mem_singleton _)
    obtain ⟨z, hz⟩ := hv
    exact ⟨⟨j, ConnectedComponents.mk v⟩, z, congrArg Subtype.val hz⟩
  have hdisj : Pairwise (fun i l : I => Disjoint (range (φ i)) (range (φ l))) := by
    rintro ⟨j, i⟩ ⟨k, l⟩ hne
    rw [Set.disjoint_left]
    rintro _ ⟨z, rfl⟩ ⟨w, he⟩
    have hpj : p (φ ⟨j, i⟩ z) ∈ range (ψ j) := (F j i z).2
    have hpk : p (φ ⟨k, l⟩ w) ∈ range (ψ k) := (F k l w).2
    by_cases hjk : j = k
    · subst k
      have hF : F j l w = F j i z := Subtype.ext he
      have hi := mem_range_self (f := F j i) z
      have hl := mem_range_self (f := F j l) w
      rw [hrange] at hi hl
      change ConnectedComponents.mk (F j i z) = i at hi
      change ConnectedComponents.mk (F j l w) = l at hl
      rw [hF, hi] at hl
      exact hne (congrArg (Sigma.mk j) hl)
    · exact Set.disjoint_left.1 (hsep hjk) hpj (he ▸ hpk)
  letI : Finite I := inferInstance
  refine ⟨I, φ, κ, d', hd', inferInstance, hφ, hdisj, hfd, hpwr, hcover, ?_⟩
  exact compactSpace_punctureFilling_of_proper_power_cover φ ψ hφ hψ
    (hp.isProperMap fun x => (hfin x).to_subtype) κ d' hd' hpwr hcover hsep

end Thurston
