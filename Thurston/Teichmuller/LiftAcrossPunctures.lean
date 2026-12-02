module

public import Thurston.Teichmuller.Pullback
public import Thurston.MS.ShrinkIsolated

@[expose] public section

/-! # Lifting a marking isotopy across the fibres and the omitted point -/

open Set Function Filter Topology TauCeti unitInterval SurfaceDynamics
open scoped Manifold

noncomputable section

namespace Thurston

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  {f : LocalMap S} {A : Set S}

/-- The continuous lift through the regular covering and the lift of the
inverse form an ambient isotopy of the regular domain. -/
def liftAmbientIsotopy (hf : Continuous f.map) (hsing : f.singularValues ⊆ A)
    (Φ : AmbientIsotopy S) (hΦA : ∀ t : I, ∀ a ∈ A, Φ.toContinuousMap (t, a) = a) :
    AmbientIsotopy (f.map ⁻¹' Aᶜ) where
  toFun := liftIsotopy f hf hsing Φ hΦA
  continuous_toFun := (liftIsotopy f hf hsing Φ hΦA).continuous
  isHomeomorph_total' := by
    let L := liftIsotopy f hf hsing Φ hΦA
    let M := liftIsotopy f hf hsing Φ.symm (symm_fixes hΦA)
    let e : (I × (f.map ⁻¹' Aᶜ)) ≃ₜ (I × (f.map ⁻¹' Aᶜ)) :=
      { toFun := fun p => (p.1, L p)
        invFun := fun p => (p.1, M p)
        left_inv := fun p => Prod.ext rfl (liftIsotopy_symm_apply_apply f hf hsing Φ hΦA p.1 p.2)
        right_inv := fun p => Prod.ext rfl (liftIsotopy_apply_symm_apply f hf hsing Φ hΦA p.1 p.2)
        continuous_toFun := continuous_fst.prodMk L.continuous
        continuous_invFun := continuous_fst.prodMk M.continuous }
    exact e.isHomeomorph
  map_zero_left' := liftIsotopy_zero f hf hsing Φ hΦA

private def extendAcrossPunctures {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] {U : Set X} (hU : IsOpen U) (Φ : AmbientIsotopy U)
    (hpunct : ∀ p ∈ frontier U, ∀ᶠ y in 𝓝[≠] p, y ∈ U) : AmbientIsotopy X :=
  Φ.extendById hU (MS.shrinksAtFrontier_of_punctured hU Φ hpunct)
    (MS.shrinksAtFrontier_of_punctured hU Φ.symm hpunct)

private theorem extendAcrossPunctures_apply_of_mem
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] {U : Set X}
    (hU : IsOpen U) (Φ : AmbientIsotopy U) (hpunct : ∀ p ∈ frontier U, ∀ᶠ y in 𝓝[≠] p, y ∈ U)
    (t : I) {x : X} (hx : x ∈ U) :
    (extendAcrossPunctures hU Φ hpunct).toContinuousMap (t, x) = Φ.toContinuousMap (t, ⟨x, hx⟩) :=
  MS.ExtendById.apply_of_mem hU Φ _ _ t hx

private theorem extendAcrossPunctures_apply_of_not_mem
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] {U : Set X}
    (hU : IsOpen U) (Φ : AmbientIsotopy U) (hpunct : ∀ p ∈ frontier U, ∀ᶠ y in 𝓝[≠] p, y ∈ U)
    (t : I) {x : X} (hx : x ∉ U) :
    (extendAcrossPunctures hU Φ hpunct).toContinuousMap (t, x) = x :=
  MS.ExtendById.apply_of_not_mem hU Φ _ _ t hx

/-- A relative isotopy lifts through an isolated-puncture map with discrete
fibres. It fixes every preimage of a mark and the omitted point, and
intertwines the original isotopy throughout the actual source. -/
theorem exists_lifted_isotopy_off_one_point
    (hf : Continuous f.map) (hsing : f.singularValues ⊆ A) (hA : A.Finite)
    {e : S} (hsource : (f.source : Set S) = {e}ᶜ)
    (hdiscrete : ∀ x : f.source, ∀ᶠ y in 𝓝[≠] x, f.map y ≠ f.map x)
    (Φ : AmbientIsotopy S) (hΦA : ∀ t : I, ∀ a ∈ A, Φ.toContinuousMap (t, a) = a) :
    ∃ Ψ : AmbientIsotopy S,
      (∀ t : I, Ψ.toContinuousMap (t, e) = e) ∧
      (∀ (t : I) (x : f.source), f.map x ∈ A → Ψ.toContinuousMap (t, x) = x) ∧
      ∀ (t : I) (x : f.source), ∃ y : f.source,
        (y : S) = Ψ.toContinuousMap (t, x) ∧ f.map y = Φ.toContinuousMap (t, f.map x) := by
  let W := f.source
  let U : Set W := f.map ⁻¹' Aᶜ
  have hU : IsOpen U := hA.isClosed.isOpen_compl.preimage hf
  have hpunct (p : W) (_ : p ∈ frontier U) : ∀ᶠ y in 𝓝[≠] p, y ∈ U := by
    have hV : (A \ {f.map p})ᶜ ∈ 𝓝 (f.map p) :=
      (hA.sdiff (t := {f.map p})).isClosed.isOpen_compl.mem_nhds (by simp)
    have hnear : f.map ⁻¹' (A \ {f.map p})ᶜ ∈ 𝓝 p := hf.continuousAt.preimage_mem_nhds hV
    filter_upwards [nhdsWithin_le_nhds hnear, hdiscrete p] with y hy hne
    exact fun h => hy ⟨h, hne⟩
  let L := liftAmbientIsotopy hf hsing Φ hΦA
  let M := extendAcrossPunctures hU L hpunct
  have hW : IsOpen (W : Set S) := f.source.isOpen
  have hpW (p : S) (hp : p ∈ frontier (W : Set S)) : ∀ᶠ y in 𝓝[≠] p, y ∈ (W : Set S) := by
    have hp' : p ∉ (f.source : Set S) := (hW.frontier_eq ▸ hp).2
    have he : p = e := by simpa [hsource] using hp'
    subst p
    apply eventually_nhdsWithin_of_forall
    intro y hy
    change y ∈ (f.source : Set S)
    rwa [hsource]
  let Ψ := extendAcrossPunctures hW M hpW
  have hΨ (t : I) (x : W) : Ψ.toContinuousMap (t, x) = M.toContinuousMap (t, x) :=
    extendAcrossPunctures_apply_of_mem hW M hpW t x.2
  have hΨe : e ∉ (f.source : Set S) := by simp [hsource]
  refine ⟨Ψ, fun t => extendAcrossPunctures_apply_of_not_mem hW M hpW t hΨe, ?_, ?_⟩
  · intro t x hx
    rw [hΨ, extendAcrossPunctures_apply_of_not_mem hU L hpunct t (show x ∉ U from fun h => h hx)]
  · intro t x
    refine ⟨M.toContinuousMap (t, x), (hΨ t x).symm, ?_⟩
    by_cases hx : x ∈ U
    · rw [extendAcrossPunctures_apply_of_mem hU L hpunct t hx]
      exact map_liftIsotopy f hf hsing Φ hΦA t ⟨x, hx⟩
    · rw [extendAcrossPunctures_apply_of_not_mem hU L hpunct t hx]
      exact (hΦA t _ (of_not_not hx)).symm

end Thurston
