module

public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Separation.Hausdorff

@[expose] public section

/-! # Homeomorphisms from compact coordinate pieces to their images -/

open Set Function Topology
noncomputable section

namespace Thurston

/-- A continuous injective parametrisation of a compact piece into a
Hausdorff space is a homeomorphism onto that piece's image. -/
def compactChartHomeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {K : Set X} (hK : IsCompact K) {f : X → Y} (hf : ContinuousOn f K) (hi : InjOn f K) :
    K ≃ₜ f '' K := by
  letI : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let g : K → f '' K := fun x => ⟨f x, mem_image_of_mem f x.2⟩
  have hc : Continuous g :=
    (continuousOn_iff_continuous_domRestrict.1 hf).subtype_mk _
  have hgi : Injective g := fun x y he => Subtype.ext (hi x.2 y.2 (congrArg Subtype.val he))
  have hgs : Surjective g := fun ⟨y, hy⟩ => by
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨⟨x, hx⟩, rfl⟩
  exact (Equiv.ofBijective g ⟨hgi, hgs⟩).toHomeomorphOfContinuousClosed hc hc.isClosedMap

@[simp]
theorem compactChartHomeomorph_apply {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {K : Set X} (hK : IsCompact K) {f : X → Y} (hf : ContinuousOn f K) (hi : InjOn f K)
    (x : K) : ((compactChartHomeomorph hK hf hi x : f '' K) : Y) = f x := rfl

end Thurston
