module

public import Thurston.PartialMap.PostsingularCoordinateChange

@[expose] public section

/-! # Singular and postsingular values under changes of coordinates -/

open Set Function Topology

namespace SurfaceDynamics.Map

private theorem mapsTo_regularValues_of_intertwining
    {S T S' T' : Type*} [TopologicalSpace S] [TopologicalSpace T]
    [TopologicalSpace S'] [TopologicalSpace T']
    {f : S → T} {g : S' → T'} (α : T ≃ₜ T') (β : S ≃ₜ S')
    (h : g ∘ β = α ∘ f) :
    MapsTo α (regularValues f) (regularValues g) := by
  rintro y ⟨V, hV, hy, hcover⟩
  refine ⟨α '' V, α.isOpenMap _ hV, mem_image_of_mem α hy, ?_⟩
  have hcomp : α ∘ (f ∘ β.symm) = g := by
    funext x
    change α (f (β.symm x)) = g x
    rw [← show g (β (β.symm x)) = α (f (β.symm x)) from congrFun h (β.symm x),
      β.apply_symm_apply]
  rw [← hcomp]
  have hVeq : α.symm ⁻¹' V = α '' V := by
    ext x
    exact ⟨fun hx => ⟨α.symm x, hx, α.apply_symm_apply x⟩,
      fun ⟨y, hy, he⟩ => by
        change α.symm x ∈ V
        rw [← he, α.symm_apply_apply]
        exact hy⟩
  rw [← hVeq]
  exact (hcover.comp_homeomorph β.symm).homeomorph_comp α

/-- Separate homeomorphic changes in the source and target preserve
the set of values with an evenly covered neighbourhood. -/
theorem regularValues_eq_image_of_intertwining
    {S T S' T' : Type*} [TopologicalSpace S] [TopologicalSpace T]
    [TopologicalSpace S'] [TopologicalSpace T']
    {f : S → T} {g : S' → T'} (α : T ≃ₜ T') (β : S ≃ₜ S')
    (h : g ∘ β = α ∘ f) :
    regularValues g = α '' regularValues f := by
  have h' : f ∘ β.symm = α.symm ∘ g := by
    funext x
    apply α.injective
    change α (f (β.symm x)) = α (α.symm (g x))
    rw [α.apply_symm_apply, ← show g (β (β.symm x)) = α (f (β.symm x))
      from congrFun h (β.symm x), β.apply_symm_apply]
  apply subset_antisymm
  · intro y hy
    exact ⟨α.symm y, mapsTo_regularValues_of_intertwining α.symm β.symm h' hy, α.apply_symm_apply y⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact mapsTo_regularValues_of_intertwining α β h hy

end SurfaceDynamics.Map

namespace SurfaceDynamics.LocalMap

/-- Left and right changes of coordinates of a partial map carry its
singular-value set by the target change of coordinates. -/
theorem singularValues_eq_image_of_coordinate_change
    {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]
    (f : LocalMap S) (g : LocalMap T) (α β : S ≃ₜ T)
    (hdom : ∀ x : S, β x ∈ g.source ↔ x ∈ f.source)
    (hmap : ∀ x : f.source, g.map ⟨β (x : S), (hdom x).2 x.2⟩ = α (f.map x)) :
    g.singularValues = α '' f.singularValues := by
  let B : f.source ≃ₜ g.source :=
    { toFun := fun x => ⟨β x, (hdom x).2 x.2⟩
      invFun := fun y => ⟨β.symm y, (hdom (β.symm y)).1 ((β.apply_symm_apply y).symm ▸ y.2)⟩
      left_inv := fun x => Subtype.ext (β.symm_apply_apply x)
      right_inv := fun y => Subtype.ext (β.apply_symm_apply y)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have he : g.map ∘ B = α ∘ f.map := funext hmap
  have hreg : g.regularValues = α '' f.regularValues :=
    Map.regularValues_eq_image_of_intertwining α B he
  ext y
  change y ∉ g.regularValues ↔ y ∈ α '' f.regularValuesᶜ
  rw [hreg]
  constructor
  · intro hy
    exact ⟨α.symm y, fun h => hy ⟨_, h, α.apply_symm_apply y⟩, α.apply_symm_apply y⟩
  · rintro ⟨x, hx, rfl⟩ ⟨z, hz, heq⟩
    exact hx (α.injective heq ▸ hz)

/-- The marked change of coordinates carries the full postsingular
set, including the last defined point of each absconding orbit. -/
theorem postsingularSet_eq_image_of_coordinate_change
    {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]
    (f : LocalMap S) (g : LocalMap T) (α β : S ≃ₜ T)
    (hdom : ∀ x : S, β x ∈ g.source ↔ x ∈ f.source)
    (hmap : ∀ x : f.source, g.map ⟨β (x : S), (hdom x).2 x.2⟩ = α (f.map x))
    (hmark : ∀ x ∈ f.postsingularSet, α x = β x) :
    g.postsingularSet = α '' f.postsingularSet :=
  f.postsingularSet_eq_image_of_marked_coordinate_change g α β hdom hmap
    (f.singularValues_eq_image_of_coordinate_change g α β hdom hmap) hmark

end SurfaceDynamics.LocalMap
