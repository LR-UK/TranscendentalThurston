module

public import Thurston.PartialMap.SingularCoordinateChange

@[expose] public section

/-! # Independent source and target coordinates for a partial map -/

open Set Function Topology

namespace SurfaceDynamics.LocalMap

variable {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]

/-- Transfer a partial map by independent homeomorphisms of source
and target. The open domain follows the source homeomorphism. -/
def coordinateRepresentative (f : LocalMap S) (α β : S ≃ₜ T) : LocalMap T where
  source := ⟨β.symm ⁻¹' (f.source : Set S), f.source.isOpen.preimage β.symm.continuous⟩
  map x := α (f.map ⟨β.symm x, x.2⟩)

@[simp]
theorem mem_coordinateRepresentative_source (f : LocalMap S) (α β : S ≃ₜ T) (x : T) :
    x ∈ (f.coordinateRepresentative α β).source ↔ β.symm x ∈ f.source := Iff.rfl

theorem coordinateRepresentative_totalize (f : LocalMap S) (α β : S ≃ₜ T)
    {x : T} (hx : x ∈ (f.coordinateRepresentative α β).source) :
    (f.coordinateRepresentative α β).totalize x = α (f.totalize (β.symm x)) := by
  rw [totalize_eq _ hx, totalize_eq _ ((mem_coordinateRepresentative_source f α β x).1 hx)]
  rfl

theorem coordinateRepresentative_totalize_apply (f : LocalMap S) (α β : S ≃ₜ T)
    {x : S} (hx : x ∈ f.source) :
    (f.coordinateRepresentative α β).totalize (β x) = α (f.totalize x) := by
  have h := (mem_coordinateRepresentative_source f α β (β x)).2
    (by simpa only [β.symm_apply_apply] using hx)
  rw [coordinateRepresentative_totalize _ _ _ h, β.symm_apply_apply]

/-- The change of source coordinates gives a homeomorphism of the domains. -/
def coordinateRepresentativeSource (f : LocalMap S) (α β : S ≃ₜ T) :
    (f.coordinateRepresentative α β).source ≃ₜ f.source where
  toFun x := ⟨β.symm x, x.2⟩
  invFun x := ⟨β x, (mem_coordinateRepresentative_source f α β (β x)).2 ((β.symm_apply_apply (x : S)).symm ▸ x.2)⟩
  left_inv x := Subtype.ext (β.apply_symm_apply x)
  right_inv x := Subtype.ext (β.symm_apply_apply x)
  continuous_toFun := (β.symm.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (β.continuous.comp continuous_subtype_val).subtype_mk _

theorem continuous_coordinateRepresentative (f : LocalMap S) (α β : S ≃ₜ T)
    (hf : Continuous f.map) :
    Continuous (f.coordinateRepresentative α β).map :=
  α.continuous.comp (hf.comp (f.coordinateRepresentativeSource α β).continuous)

theorem isOpenMap_coordinateRepresentative (f : LocalMap S) (α β : S ≃ₜ T)
    (hf : IsOpenMap f.map) :
    IsOpenMap (f.coordinateRepresentative α β).map :=
  α.isOpenMap.comp (hf.comp (f.coordinateRepresentativeSource α β).isOpenMap)

theorem coordinateRepresentative_source_eq_compl_singleton (f : LocalMap S)
    (α β : S ≃ₜ T) {e : S} (he : (f.source : Set S) = {e}ᶜ) :
    ((f.coordinateRepresentative α β).source : Set T) = {β e}ᶜ := by
  ext x
  change β.symm x ∈ (f.source : Set S) ↔ x ∈ {β e}ᶜ
  simp only [he, mem_compl_iff, mem_singleton_iff]
  exact not_congr (β.symm_apply_eq)

end SurfaceDynamics.LocalMap
