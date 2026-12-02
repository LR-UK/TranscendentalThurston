module

public import Thurston.PartialMap.PuncturedLiftModulus
public import Thurston.PartialMap.ClosedLiftHomotopy
public import Thurston.Donor.ELC.PuncturedComponents
public import Thurston.MS.LocalInverse
public import Thurston.Cylinder.CaseERay
public import TauCeti.Topology.Homotopy.AddCircle

@[expose] public section

/-! # Relative essentiality at an intermediate level of a holomorphic covering -/

open Set Function Metric Filter Topology SurfaceDynamics.BKL
open LiZhongQC
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

variable {B E Y : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  [TopologicalSpace E] [T2Space E] [ChartedSpace ℂ E] [IsManifold 𝓘(ℂ) ω E]
  [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ChartedSpace ℂ Y]
  [IsManifold 𝓘(ℂ) ω Y] {A : Finset Y}

/-- A lift with a simple marked class cannot project into a punctured coordinate disc
up to a free homotopy of the target. -/
theorem not_essential_or_peripheral_of_lift_into_punctured_chart
    {π : ℂ → Y} (hπ : MS.IsHoloDiscCover (A : Set Y) π)
    {p : E → B} (cov : IsCoveringMap p)
    (hp : ∀ y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) p y)
    (J : C(E, puncturedOpens A)) (hJi : Injective J)
    (hJh : ∀ y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) J y)
    {W : Set B} (hW : IsOpen W) (κh : W ≃ₜ puncturedUnitDisc) {κ : B → ℂ}
    (hκ : ∀ w : W, κ w = κh w)
    (hκh : ∀ w ∈ W, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) κ w)
    {β : C(Circle, B)} (L : ClosedCircleLift p β)
    {β' : C(Circle, B)} (H : β.Homotopy β') (hβ' : ∀ t, β' t ∈ W) :
    ¬ IsEssentialLoop (J.comp L.loop) ∨ IsPeripheralLoop A (J.comp L.loop) := by
  obtain ⟨a, F, -, ha⟩ := cov.exists_homotopic_lift_comp H
    (circlePower (L.degree : ℤ)) (funext L.projection)
  let U := p ⁻¹' W
  have hU : IsOpen U := hW.preimage cov.continuous
  have hUa (t : Circle) : a t ∈ U := by
    change p (a t) ∈ W
    rw [show p (a t) = β' (circlePower (L.degree : ℤ) t) from congrFun ha t]
    exact hβ' _
  let aU : C(Circle, U) := ⟨fun t => ⟨a t, hUa t⟩, a.continuous.subtype_mk _⟩
  let T := connectedComponent (aU 1)
  haveI : LocallyPathConnectedSpace E := ChartedSpace.locallyPathConnectedSpace ℂ E
  haveI : LocallyPathConnectedSpace (U : Set E) := hU.locallyPathConnectedSpace
  have hTo : IsOpen T := isOpen_connectedComponent
  haveI : LocallyPathConnectedSpace T := hTo.locallyPathConnectedSpace
  haveI : PathConnectedSpace T :=
    isPathConnected_iff_pathConnectedSpace.1 ((hTo.isConnected_iff_isPathConnected).1 isConnected_connectedComponent)
  let iT : T → E := fun z => z.1.1
  have hiT : Continuous iT := continuous_subtype_val.comp continuous_subtype_val
  have hiTi : Injective iT := Subtype.val_injective.comp Subtype.val_injective
  have hTmem (z : T) : p (iT z) ∈ W := z.1.2
  have haT (t : Circle) : aU t ∈ T :=
    (isPreconnected_range aU.continuous).subset_connectedComponent (mem_range_self 1) (mem_range_self t)
  let aT : C(Circle, T) := ⟨fun t => ⟨aU t, haT t⟩, aU.continuous.subtype_mk _⟩
  let r : U → puncturedUnitDisc := κh ∘ W.restrictPreimage p
  have hr : IsCoveringMap r := ((cov.isCoveringMapOn.mono (subset_univ W)).isCoveringMap_restrictPreimage).homeomorph_comp κh
  have hrT := covering_connectedComponent_puncturedDisc hr (aU 1)
  have hcla : (J.comp a).Homotopic (J.comp L.loop) :=
    (ContinuousMap.Homotopic.refl J).comp (show L.loop.Homotopic a from ⟨F⟩).symm
  rcases puncturedDisc_covering_dichotomy hrT ⟨aU 1, mem_connectedComponent⟩ with hsc | ⟨d, hd, e, he⟩
  · left
    letI : SimplyConnectedSpace T := hsc
    let iJ : C(T, puncturedOpens A) := ⟨J ∘ iT, J.continuous.comp hiT⟩
    letI : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
    let U₁ := AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
    let a₁ := aT.comp (U₁ : C(AddCircle (1 : ℝ), Circle))
    obtain ⟨y, hy⟩ := a₁.nullhomotopic_addCircle_of_simplyConnectedSpace
    have hh := hy.comp (ContinuousMap.Homotopic.refl (U₁.symm : C(Circle, AddCircle (1 : ℝ))))
    have heq : a₁.comp (U₁.symm : C(Circle, AddCircle (1 : ℝ))) = aT := by
      apply ContinuousMap.ext
      intro t
      change aT (U₁ (U₁.symm t)) = aT t
      rw [U₁.apply_symm_apply]
    rw [heq] at hh
    have hy : aT.Homotopic (ContinuousMap.const Circle y) := hh
    intro hs
    apply hs (iJ y)
    exact hcla.symm.trans ((ContinuousMap.Homotopic.refl iJ).comp hy)
  · let P : Set ℂ := puncturedUnitDisc
    let k : ℂ → E := codRestrictOpens puncturedUnitDisc id (e ⟨aU 1, mem_connectedComponent⟩) |>
      fun k' => iT ∘ e.symm ∘ k'
    have hk (z : ℂ) (hz : z ∈ P) : k z = iT (e.symm ⟨z, hz⟩) := by
      change iT (e.symm (codRestrictOpens puncturedUnitDisc id _ z)) =
        iT (e.symm ⟨z, hz⟩)
      exact congrArg (iT ∘ e.symm) (Subtype.ext (val_codRestrictOpens hz))
    have hkc : ContinuousOn k P := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (hiT.comp e.symm.continuous).congr (fun z => (hk z z.2).symm)
    have hki : InjOn k P := fun z hz w hw hzw => by
      rw [hk z hz, hk w hw] at hzw
      exact congrArg Subtype.val (e.symm.injective (hiTi hzw))
    let v : E → ℂ := κ ∘ p
    have hv (z : ℂ) (hz : z ∈ P) : v (k z) = z ^ d := by
      rw [hk z hz]
      let w := e.symm ⟨z, hz⟩
      change κ (p (iT w)) = z ^ d
      rw [hκ ⟨p (iT w), hTmem w⟩]
      have hh := he w
      change (κh ⟨p (iT w), hTmem w⟩ : ℂ) = (e w : ℂ) ^ d at hh
      rw [hh, show e w = ⟨z, hz⟩ from e.apply_symm_apply _]
    have hvh (y : E) (hy : y ∈ U) :
        MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) v y := (hκh (p y) hy).comp y (hp y)
    have hvi (y : E) (hy : y ∈ U) : ∃ N ∈ 𝓝 y, InjOn v N := by
      obtain ⟨l, hl, hle⟩ := cov.isLocalHomeomorph y
      refine ⟨l.source ∩ U, inter_mem (l.open_source.mem_nhds hl) (hU.mem_nhds hy), ?_⟩
      intro u hu w hw heq
      apply l.injOn hu.1 hw.1
      rw [← hle]
      have he : κh ⟨p u, hu.2⟩ = κh ⟨p w, hw.2⟩ := by
        apply Subtype.ext
        rw [← hκ ⟨p u, hu.2⟩, ← hκ ⟨p w, hw.2⟩]
        exact heq
      exact congrArg Subtype.val (κh.injective he)
    have hPk : ∀ z ∈ P, k z ∈ U := fun z hz => by rw [hk z hz]; exact hTmem _
    have hkd (z : ℂ) (hz : z ∈ P) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) k z := by
      obtain ⟨s, hs, hse⟩ := MS.exists_localInverse_of_isOpen hU hvh hvi _ (hPk z hz)
      have hzn := puncturedUnitDisc.isOpen.mem_nhds hz
      have hsz : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) s (z ^ d) := by rwa [hv z hz] at hs
      refine (hsz.comp z (mdifferentiableAt_iff_differentiableAt.2 (differentiableAt_pow d))).congr_of_eventuallyEq ?_
      filter_upwards [(hkc.continuousAt hzn).eventually hse, hzn] with w hsw hw
      exact hsw.symm.trans (congrArg s (hv w hw))
    have hka (t : Circle) : a t = k (e (aT t)) := by
      rw [hk _ (e (aT t)).2, e.symm_apply_apply]
      rfl
    apply not_essential_or_peripheral_of_homotopic_into_punctured_disc hπ
      (e := J ∘ k) (R := 1) zero_lt_one (hJi.comp_injOn hki)
      (fun z hz => (hJh _).comp z (hkd z hz)) (J.comp L.loop) (J.comp a)
      (hJi.comp L.simple) hcla
    rintro _ ⟨t, rfl⟩
    exact ⟨e (aT t), (e (aT t)).2, congrArg J (hka t).symm⟩

end Thurston
