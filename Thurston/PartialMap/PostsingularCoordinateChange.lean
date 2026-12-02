module

public import Thurston.PartialMap.PostsingularSet

@[expose] public section

/-! # The post-singular marking is transported by a marked coordinate change -/

open Set
namespace SurfaceDynamics.LocalMap

/-- Changing the source and target coordinates separately preserves
the post-singular set when the two coordinate changes agree on that
set. The agreement of domains preserves where a forward orbit stops. -/
theorem postsingularSet_eq_image_of_marked_coordinate_change
    {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]
    (f : LocalMap S) (g : LocalMap T) (α β : S ≃ₜ T)
    (hdom : ∀ x : S, β x ∈ g.source ↔ x ∈ f.source)
    (hmap : ∀ x : f.source, g.map ⟨β (x : S), (hdom x).2 x.2⟩ = α (f.map x))
    (hsing : g.singularValues = α '' f.singularValues)
    (hmark : ∀ x ∈ f.postsingularSet, α x = β x) :
    g.postsingularSet = α '' f.postsingularSet := by
  apply Subset.antisymm
  · apply g.postsingularSet_subset_of_forward
    · rw [hsing]
      exact image_mono f.singularValues_subset_postsingularSet
    · rintro ⟨y, hy⟩ ⟨x, hx, hxy⟩
      have hxy' : β x = y := (hmark x hx).symm.trans hxy
      have hxSource : x ∈ f.source := (hdom x).1 (hxy'.symm ▸ hy)
      have hs : (⟨β x, (hdom x).2 hxSource⟩ : g.source) = ⟨y, hy⟩ := Subtype.ext hxy'
      exact ⟨f.map ⟨x, hxSource⟩, f.map_mem_postsingularSet _ hx,
        (hmap ⟨x, hxSource⟩).symm.trans (congrArg g.map hs)⟩
  · have hpre : f.postsingularSet ⊆ f.postsingularSet ∩ α ⁻¹' g.postsingularSet := by
      apply f.postsingularSet_subset_of_forward
      · intro x hx
        exact ⟨f.singularValues_subset_postsingularSet hx,
          g.singularValues_subset_postsingularSet (hsing.symm ▸ mem_image_of_mem α hx)⟩
      · intro x hx
        refine ⟨f.map_mem_postsingularSet x hx.1, ?_⟩
        show α (f.map x) ∈ g.postsingularSet
        rw [← hmap]
        apply g.map_mem_postsingularSet
        change β (x : S) ∈ g.postsingularSet
        rw [← hmark x hx.1]
        exact hx.2
    rintro _ ⟨x, hx, rfl⟩
    exact (hpre hx).2

end SurfaceDynamics.LocalMap
