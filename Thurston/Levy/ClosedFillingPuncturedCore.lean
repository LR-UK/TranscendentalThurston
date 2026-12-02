module

public import Thurston.Levy.PunctureClosedFilling
public import Thurston.Levy.PunctureFillingInterior
public import Thurston.Levy.PlacedPuncturedCore

@[expose] public section

/-! # The cut's compact filling, with its individual boundary labels -/

open Set Function Metric Topology TauCeti
noncomputable section
namespace Thurston

local notation "𝔻*" => Set.Elem (ball (0 : ℂ) 1 \ {0})

/-- The cut in the punctured surface is homeomorphic to the same
bordered core in the filled surface. Each circle retains its cap label. -/
theorem exists_closed_filling_of_punctured_core
    {X I : Type*} [TopologicalSpace X]
    (φ : I → 𝔻* → X) (hφ : ∀ i, IsOpenEmbedding (φ i))
    (hsep : Pairwise fun i j => Disjoint (range (φ i)) (range (φ j)))
    (r : I → ℝ) (hr : ∀ i, 0 < r i) (hr₁ : ∀ i, r i < 1) :
    let K := (⋃ i, φ i '' {z : 𝔻* | ‖(z : ℂ)‖ < r i})ᶜ
    ∃ (L : Set (PunctureFilling φ)) (F : ClosedDiscFilling I (PunctureFilling φ) L) (E : K ≃ₜ L),
      (∀ x : K, (E x : PunctureFilling φ) = PunctureFilling.incl φ x) ∧
      ∀ (i : I) (x : K), (E x : PunctureFilling φ) ∈ F.boundary i ↔
        (x : X) ∈ range (fun z : Circle => φ i (puncturedCapCircle (hr i) (hr₁ i) z)) := by
  intro K
  let d := PunctureFilling.disc φ
  let a := PunctureFilling.incl φ
  let L := (⋃ i, d i '' (Subtype.val ⁻¹' ball (0 : ℂ) (r i)))ᶜ
  obtain ⟨F, hF⟩ := exists_closed_disc_filling_of_filled_cover_varying_radii φ hφ hsep r hr hr₁
  have hK (x : X) : a x ∈ L ↔ x ∈ K := by
    change a x ∉ ⋃ i, d i '' (Subtype.val ⁻¹' ball (0 : ℂ) (r i)) ↔
      x ∉ ⋃ i, φ i '' {z : 𝔻* | ‖(z : ℂ)‖ < r i}
    apply not_congr
    constructor
    · intro h
      obtain ⟨i, z, hz, he⟩ := mem_iUnion.1 h
      obtain ⟨w, hw, hwx⟩ := PunctureFilling.disc_eq_incl_iff.1 he
      have hv : (w : ℂ) = (z : ℂ) := congrArg Subtype.val hw
      exact mem_iUnion.2 ⟨i, w, mem_ball_zero_iff.1 (hv.symm ▸ hz), hwx⟩
    · intro h
      obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 h
      let w := inclusion sdiff_subset z
      exact mem_iUnion.2 ⟨i, w, mem_ball_zero_iff.2 hz, PunctureFilling.disc_inclusion i z⟩
  have hRange : range (a ∘ (Subtype.val : K → X)) = L := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact (hK x).2 x.2
    · intro hy
      have hIn : y ∈ range a := by
        revert hy
        refine PunctureFilling.induction ?_ ?_ y
        · intro x _
          exact mem_range_self x
        · intro i hi
          exfalso
          apply hi
          exact mem_iUnion.2 ⟨i, 0, mem_ball_self (hr i), PunctureFilling.disc_zero i⟩
      obtain ⟨x, rfl⟩ := hIn
      exact ⟨⟨x, (hK x).1 hy⟩, rfl⟩
  let hA := PunctureFilling.isOpenEmbedding_incl (fun i => (hφ i).continuous)
  let E : K ≃ₜ L := (hA.isEmbedding.comp IsEmbedding.subtypeVal).toHomeomorph.trans (Homeomorph.setCongr hRange)
  refine ⟨L, F, E, fun _ => rfl, ?_⟩
  intro i x
  change a x ∈ F.boundary i ↔ (x : X) ∈ range (φ i ∘ puncturedCapCircle (hr i) (hr₁ i))
  rw [hF i, range_comp, range_puncturedCapCircle]
  constructor
  · rintro ⟨z, hz, he⟩
    obtain ⟨w, hw, hwx⟩ := PunctureFilling.disc_eq_incl_iff.1 he
    have hv : (w : ℂ) = (z : ℂ) := congrArg Subtype.val hw
    exact ⟨w, mem_sphere_zero_iff_norm.1 (hv.symm ▸ hz), hwx⟩
  · rintro ⟨z, hz, he⟩
    let w := inclusion sdiff_subset z
    exact ⟨w, mem_sphere_zero_iff_norm.2 hz,
      (PunctureFilling.disc_inclusion i z).trans (congrArg a he)⟩

end Thurston

