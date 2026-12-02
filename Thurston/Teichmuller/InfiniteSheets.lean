module

public import Thurston.Teichmuller.BoundedOrbit

@[expose] public section

/-! # Infinite sheets from infinite fibres

* `IsCoveringMap.exists_sheets`: a covering map `p : E → X` of a locally connected space has, over
  a connected open neighbourhood `D` of any point `x`, one sheet through each point of the fibre.
  Each sheet is open and connected and mapped injectively onto `D`. Distinct fibre points give
  disjoint sheets.
* `hasInfiniteSheets_of_infinite_fibre`: let `V₀` be the connected component of `W_reg` through
  `x₀`, and suppose `f` has infinitely many preimages of some `y ∉ A` in `V₀`. Then
  `HasInfiniteSheets f V₀`. The regular part of `f` is a covering of `S ∖ A`, and each sheet
  through a point of `V₀` is connected, so it lies in `V₀`.
* `TeichM.pullback_fixed_or_unbounded_of_infinite_fibre`: the bounded-orbit alternative with the
  infinite-degree hypothesis stated on fibres.
-/

universe u

open Set Filter Topology SurfaceDynamics LiZhongQC
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

/-- **Sheets of a covering over a connected neighbourhood.** -/
theorem IsCoveringMap.exists_sheets {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [LocallyConnectedSpace X] {p : E → X} (hp : IsCoveringMap p) (x : X) :
    ∃ D : Set X, IsOpen D ∧ IsPreconnected D ∧ x ∈ D ∧ ∃ sh : E → Set E,
      (∀ e, p e = x → IsOpen (sh e) ∧ IsPreconnected (sh e) ∧ e ∈ sh e ∧ InjOn p (sh e) ∧
        p '' sh e = D) ∧
      ∀ e e', p e = x → p e' = x → e ≠ e' → Disjoint (sh e) (sh e') := by
  classical
  obtain ⟨hdisc, U, hxU, hU, hpU, H, hH⟩ := hp x
  haveI := hdisc
  set D := connectedComponentIn U x with hD
  have hDo : IsOpen D := hU.connectedComponentIn
  have hDc : IsPreconnected D := isPreconnected_connectedComponentIn
  have hxD : x ∈ D := mem_connectedComponentIn hxU
  have hDU : D ⊆ U := connectedComponentIn_subset U x
  have hDU' : IsPreconnected (Subtype.val ⁻¹' D : Set U) := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_eq_right.2 hDU]
    exact hDc
  refine ⟨D, hDo, hDc, hxD, fun e => if he : p e ∈ U then
    Subtype.val '' (H ⁻¹' ((Subtype.val ⁻¹' D : Set U) ×ˢ {(H ⟨e, he⟩).2})) else ∅, ?_, ?_⟩
  · intro e hex
    have he : p e ∈ U := hex ▸ hxU
    simp only [dif_pos he]
    set i := (H ⟨e, he⟩).2 with hi
    set T : Set (U × (p ⁻¹' {x})) := (Subtype.val ⁻¹' D : Set U) ×ˢ {i} with hT
    have hTo : IsOpen T := (hDo.preimage continuous_subtype_val).prod (isOpen_discrete _)
    refine ⟨hpU.isOpenMap_subtype_val _ (hTo.preimage H.continuous), ?_, ?_, ?_, ?_⟩
    · rw [← H.image_symm]
      exact ((hDU'.prod isPreconnected_singleton).image _ H.symm.continuous.continuousOn).image _
        continuous_subtype_val.continuousOn
    · refine ⟨⟨e, he⟩, ⟨?_, rfl⟩, rfl⟩
      show ((H ⟨e, he⟩).1 : X) ∈ D
      rw [hH]; rw [show p (⟨e, he⟩ : p ⁻¹' U) = p e from rfl, hex]; exact hxD
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
      have h1 : (H a).1 = (H b).1 := Subtype.ext (by rw [hH, hH]; exact hab)
      have h2 : (H a).2 = (H b).2 := ha.2.trans hb.2.symm
      rw [H.injective (Prod.ext h1 h2)]
    · ext y
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        have := ha.1
        simp only [mem_preimage] at this
        rw [hH] at this
        exact this
      · intro hy
        refine ⟨(H.symm (⟨y, hDU hy⟩, i) : E), ⟨H.symm (⟨y, hDU hy⟩, i), ?_, rfl⟩, ?_⟩
        · show H (H.symm _) ∈ T
          rw [H.apply_symm_apply]; exact ⟨hy, rfl⟩
        · have := hH (H.symm (⟨y, hDU hy⟩, i))
          rw [H.apply_symm_apply] at this
          exact this.symm
  · intro e e' hex hex' hne
    have he : p e ∈ U := hex ▸ hxU
    have he' : p e' ∈ U := hex' ▸ hxU
    simp only [dif_pos he, dif_pos he']
    rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    have hab' : b = a := Subtype.ext hab
    subst hab'
    have hi : (H ⟨e, he⟩).2 = (H ⟨e', he'⟩).2 := ha.2.symm.trans hb.2
    have h1 : (H ⟨e, he⟩).1 = (H ⟨e', he'⟩).1 := Subtype.ext (by
      rw [hH, hH]; exact hex.trans hex'.symm)
    exact hne (congrArg Subtype.val (H.injective (Prod.ext h1 hi)))

section Sheets

variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] [LocallyConnectedSpace S]

/-- **Infinite fibres in a component of `W_reg` give infinitely many sheets.** -/
theorem hasInfiniteSheets_of_infinite_fibre (f : LocalMap S) (hf : Continuous f.map) {A : Set S}
    (hA : IsClosed A) (hsing : f.singularValues ⊆ A) {x₀ y : S} (hy : y ∉ A)
    (hinf : {x | x ∈ connectedComponentIn (regDomain f A) x₀ ∧ f.totalize x = y}.Infinite) :
    HasInfiniteSheets f (connectedComponentIn (regDomain f A) x₀) := by
  classical
  set V₀ := connectedComponentIn (regDomain f A) x₀ with hV₀
  set p := (Aᶜ).restrictPreimage f.map with hp
  have hpc : IsCoveringMap p := isCoveringMap_regular f hsing
  haveI : LocallyConnectedSpace (Aᶜ : Set S) := hA.isOpen_compl.locallyConnectedSpace
  obtain ⟨D, hDo, -, hyD, sh, hsh, hshd⟩ := IsCoveringMap.exists_sheets hpc ⟨y, hy⟩
  -- the inclusion of the regular part
  set ι : f.map ⁻¹' Aᶜ → S := fun e => ((e : f.source) : S) with hι
  have hιo : IsOpenMap ι :=
    (f.source.isOpen.isOpenMap_subtype_val).comp
      ((hf.isOpen_preimage _ hA.isOpen_compl).isOpenMap_subtype_val)
  have hιc : Continuous ι := continuous_subtype_val.comp continuous_subtype_val
  have hιi : Function.Injective ι := Subtype.val_injective.comp Subtype.val_injective
  have hιt : ∀ e, f.totalize (ι e) = ((p e : (Aᶜ : Set S)) : S) := fun e =>
    f.totalize_eq (e : f.source).2
  have hιr : ∀ e, ι e ∈ regDomain f A := fun e => by
    refine ⟨(e : f.source).2, ?_⟩
    show f.totalize (ι e) ∈ Aᶜ
    rw [hιt]; exact (p e).2
  -- lifting points of `W_reg`
  have hlift : ∀ x ∈ regDomain f A, ∃ e, ι e = x ∧ ((p e : (Aᶜ : Set S)) : S) = f.totalize x := by
    intro x hx
    refine ⟨⟨⟨x, hx.1⟩, ?_⟩, rfl, ?_⟩
    · show f.map ⟨x, hx.1⟩ ∈ Aᶜ
      rw [← f.totalize_eq hx.1]; exact hx.2
    · exact (f.totalize_eq hx.1).symm
  refine ⟨Subtype.val '' D, hA.isOpen_compl.isOpenMap_subtype_val D hDo,
    ⟨y, ⟨y, hy⟩, hyD, rfl⟩, fun m => ?_⟩
  obtain ⟨t, hts, htc⟩ := hinf.exists_subset_card_eq m
  set pt : Fin m → S := fun i => ((t.equivFinOfCardEq htc).symm i : S) with hpt
  have hpti : Function.Injective pt := fun i j h =>
    (t.equivFinOfCardEq htc).symm.injective (Subtype.ext h)
  have hptm : ∀ i, pt i ∈ V₀ ∧ f.totalize (pt i) = y := fun i => hts (Subtype.prop _)
  have hptr : ∀ i, pt i ∈ regDomain f A := fun i =>
    connectedComponentIn_subset _ _ (hptm i).1
  choose e he1 he2 using fun i => hlift (pt i) (hptr i)
  have hep : ∀ i, p (e i) = ⟨y, hy⟩ := fun i => Subtype.ext (by rw [he2 i, (hptm i).2])
  refine ⟨fun i => ι '' sh (e i), fun i => ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact hιo _ (hsh (e i) (hep i)).1
  · -- the sheet through `pt i` lies in the component `V₀`
    obtain ⟨-, hc, hmem, -, -⟩ := hsh (e i) (hep i)
    have hsub : ι '' sh (e i) ⊆ regDomain f A := by
      rintro _ ⟨a, -, rfl⟩; exact hιr a
    have h1 := (hc.image ι hιc.continuousOn).subset_connectedComponentIn
      ⟨e i, hmem, he1 i⟩ hsub
    rw [hV₀, connectedComponentIn_eq (hptm i).1]
    exact h1
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
    rw [hιt, hιt] at h
    rw [(hsh (e i) (hep i)).2.2.2.1 ha hb (Subtype.ext h)]
  · rw [image_image]
    simp_rw [hιt]
    rw [← image_image (g := Subtype.val) (f := p), (hsh (e i) (hep i)).2.2.2.2]
  · intro i j hij
    have hne : e i ≠ e j := fun h => hij (hpti (by rw [← he1 i, ← he1 j, h]))
    exact (Set.disjoint_image_iff hιi).2 (hshd _ _ (hep i) (hep j) hne)

end Sheets

/-- The finite-type range of the paper: `(g, n, 0)` is non-exceptional iff `2g - 2 + n > 0`. -/
theorem not_isExceptionalType_iff (g n : ℕ) : ¬ IsExceptionalType g n 0 ↔ 2 < 2 * g + n := by
  unfold IsExceptionalType
  constructor
  · intro h
    by_contra hle
    apply h
    have hg : g ≤ 1 := by omega
    have hn : n ≤ 2 := by omega
    interval_cases g <;> interval_cases n <;> simp_all
  · rintro h (h1 | h1 | h1 | h1 | h1 | h1 | h1) <;> simp only [Prod.mk.injEq] at h1 <;> omega

namespace TeichM

variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S} {g : ℕ}

/-- **The bounded-orbit alternative, infinite degree on a component.** Let some `y ∉ A` have
infinitely many preimages in one connected component of `W_reg`. Then either `σ` has a unique
fixed point attracting every orbit, or every orbit is unbounded. -/
theorem pullback_fixed_or_unbounded_of_infinite_fibre (hg : HasGenus S g)
    (hex : ¬ IsExceptionalType g A.card 0) {f : LocalMap S} (h : PullbackHyp (A : Set S) f)
    {x₀ y : S} (hy : y ∉ (A : Set S))
    (hinf : {x | x ∈ connectedComponentIn (regDomain f (A : Set S)) x₀ ∧
      f.totalize x = y}.Infinite) :
    (∃ p : TeichM S A hg hex, pullbackM hg hex h p = p ∧
        (∀ q : TeichM S A hg hex, pullbackM hg hex h q = q → q = p) ∧
        ∀ x : TeichM S A hg hex, Tendsto (fun n => (pullbackM hg hex h)^[n] x) atTop (𝓝 p)) ∨
      ∀ x : TeichM S A hg hex,
        ¬ Bornology.IsBounded (range fun n => (pullbackM hg hex h)^[n] x) := by
  haveI : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have hAc : IsClosed (A : Set S) := A.finite_toSet.isClosed
  have hV : IsOpen (regDomain f (A : Set S)) := isOpen_regDomain h.continuous hAc
  exact pullback_fixed_or_unbounded hg hex h hV.connectedComponentIn
    isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
    (hasInfiniteSheets_of_infinite_fibre f h.continuous hAc h.singularValues hy hinf)

end TeichM

end Thurston

end
