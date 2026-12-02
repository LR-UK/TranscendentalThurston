module

public import Thurston.Teichmuller.LiftAcrossPunctures

@[expose] public section

/-! # Marking isotopies for total maps with discrete fibres -/

open Set Function Filter Topology TauCeti unitInterval SurfaceDynamics
open scoped Manifold
noncomputable section

namespace Thurston

/-- Lift a marking isotopy through a total map with discrete fibres.
The extension across the preimages of the marks fixes them pointwise. -/
theorem exists_lifted_isotopy_of_total_map
    {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
    {f : LocalMap S} {A : Set S}
    (hf : Continuous f.map) (hsing : f.singularValues ⊆ A) (hA : A.Finite)
    (hFull : (f.source : Set S) = univ)
    (hdisc : ∀ x : f.source, ∀ᶠ y in 𝓝[≠] x, f.map y ≠ f.map x)
    (Φ : AmbientIsotopy S) (hΦA : ∀ t : I, ∀ a ∈ A, Φ.toContinuousMap (t, a) = a) :
    ∃ Ψ : AmbientIsotopy S,
      (∀ (t : I) (x : S), f.totalize x ∈ A → Ψ.toContinuousMap (t, x) = x) ∧
      ∀ (t : I) (x : S), f.totalize (Ψ.toContinuousMap (t, x)) =
        Φ.toContinuousMap (t, f.totalize x) := by
  let U : Set f.source := f.map ⁻¹' Aᶜ
  have hU : IsOpen U := hA.isClosed.isOpen_compl.preimage hf
  have hPunct (p : f.source) (_ : p ∈ frontier U) : ∀ᶠ y in 𝓝[≠] p, y ∈ U := by
    have hV : (A \ {f.map p})ᶜ ∈ 𝓝 (f.map p) :=
      (hA.sdiff (t := {f.map p})).isClosed.isOpen_compl.mem_nhds (by simp)
    have hNear : f.map ⁻¹' (A \ {f.map p})ᶜ ∈ 𝓝 p := hf.continuousAt.preimage_mem_nhds hV
    filter_upwards [nhdsWithin_le_nhds hNear, hdisc p] with y hy hne
    exact fun h => hy ⟨h, hne⟩
  let L := liftAmbientIsotopy hf hsing Φ hΦA
  let M := L.extendById hU (MS.shrinksAtFrontier_of_punctured hU L hPunct)
    (MS.shrinksAtFrontier_of_punctured hU L.symm hPunct)
  let E : f.source ≃ₜ S := (Homeomorph.setCongr hFull).trans (Homeomorph.Set.univ S)
  have hE (x : f.source) : E x = (x : S) := rfl
  let C := (Homeomorph.refl I).prodCongr E
  let T := (C.symm.trans M.totalHomeomorph).trans C
  let Ψ : AmbientIsotopy S :=
    { toFun := fun p => E (M.toContinuousMap (p.1, E.symm p.2))
      continuous_toFun := E.continuous.comp (M.toContinuousMap.continuous.comp C.symm.continuous)
      isHomeomorph_total' := by
        convert T.isHomeomorph using 1
        funext p
        simp [T, C, Prod.map, AmbientIsotopy.totalHomeomorph_apply]
      map_zero_left' := fun x => by rw [M.map_zero_left, E.apply_symm_apply] }
  have hΨ (t : I) (x : f.source) :
      Ψ.toContinuousMap (t, (x : S)) = (M.toContinuousMap (t, x) : S) := by
    change E (M.toContinuousMap (t, E.symm (x : S))) = _
    rw [← hE x, E.symm_apply_apply]
    exact hE _
  refine ⟨Ψ, ?_, ?_⟩
  · intro t x hx
    have hxFull : x ∈ (f.source : Set S) := by simp [hFull]
    let y : f.source := ⟨x, hxFull⟩
    have hy : y ∉ U := by
      have h := (f.totalize_eq hxFull) ▸ hx
      exact fun hn => hn h
    rw [hΨ t y, MS.ExtendById.apply_of_not_mem hU L _ _ t hy]
  · intro t x
    have hxFull : x ∈ (f.source : Set S) := by simp [hFull]
    let y : f.source := ⟨x, hxFull⟩
    rw [hΨ t y, f.totalize_eq (M.toContinuousMap (t, y)).2, f.totalize_eq hxFull]
    by_cases hy : y ∈ U
    · rw [MS.ExtendById.apply_of_mem hU L _ _ t hy]
      exact map_liftIsotopy f hf hsing Φ hΦA t ⟨y, hy⟩
    · rw [MS.ExtendById.apply_of_not_mem hU L _ _ t hy]
      exact (hΦA t _ (of_not_not hy)).symm

end Thurston