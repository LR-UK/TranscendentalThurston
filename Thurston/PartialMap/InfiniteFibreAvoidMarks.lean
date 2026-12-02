module

public import Thurston.PartialMap.InfiniteFibrePuncture

@[expose] public section

/-! # An infinite regular fibre persists away from finitely many marks -/

open Set Filter Topology Function

namespace SurfaceDynamics.LocalMap

variable {S : Type*} [TopologicalSpace S] [T1Space S]

/-- Even covering preserves the number of sheets near a regular value.
A nearby value with infinitely many preimages can be chosen outside
any prescribed finite set. -/
theorem exists_infinite_regular_fibre_avoiding
    (f : LocalMap S) {y : S} (hy : y ∈ f.regularValues) (hya : NeBot (𝓝[≠] y))
    (hinf : ((f.source : Set S) ∩ f.totalize ⁻¹' {y}).Infinite)
    {A : Set S} (hA : A.Finite) :
    ∃ z ∈ f.regularValues, z ∉ A ∧ ((f.source : Set S) ∩ f.totalize ⁻¹' {z}).Infinite := by
  classical
  obtain ⟨V, hVo, hyv, hV⟩ := hy
  obtain ⟨_, U, hyU, hU, _, H, hH⟩ := hV y hyv
  haveI : NeBot (𝓝[≠] y) := hya
  have hW : (U ∩ V).Infinite := infinite_of_mem_nhds y (inter_mem (hU.mem_nhds hyU) (hVo.mem_nhds hyv))
  obtain ⟨z, hz, hzA⟩ : ∃ z ∈ U ∩ V, z ∉ A := by
    by_contra! hn
    exact hW (hA.subset hn)
  refine ⟨z, ⟨V, hVo, hz.2, hV⟩, hzA, ?_⟩
  let I := f.map ⁻¹' ({y} : Set S)
  haveI : Infinite (↥((f.source : Set S) ∩ f.totalize ⁻¹' {y})) := hinf.to_subtype
  let B : ((f.source : Set S) ∩ f.totalize ⁻¹' {y} : Set S) → I := fun x =>
    ⟨⟨x, x.2.1⟩, (f.totalize_eq x.2.1).symm.trans x.2.2⟩
  have hB : Injective B := fun _ _ hb =>
    Subtype.ext (congrArg (fun t : I => (t.1 : S)) hb)
  haveI : Infinite I := Infinite.of_injective B hB
  let b (i : I) : S := (H.symm (⟨z, hz.1⟩, i)).1
  have hb : Injective b := by
    intro i j hij
    exact congrArg Prod.snd (H.symm.injective (Subtype.ext (Subtype.ext hij)))
  apply (infinite_range_of_injective hb).mono
  rintro _ ⟨i, rfl⟩
  have hbs : b i ∈ (f.source : Set S) := (H.symm (⟨z, hz.1⟩, i)).1.2
  refine ⟨hbs, ?_⟩
  change f.totalize (b i) = z
  rw [f.totalize_eq hbs]
  have he := (hH (H.symm (⟨z, hz.1⟩, i))).symm
  rwa [H.apply_symm_apply] at he

end SurfaceDynamics.LocalMap
