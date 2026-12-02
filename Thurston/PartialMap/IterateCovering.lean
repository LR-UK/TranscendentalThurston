module

public import Thurston.PartialMap.IterateDomain
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Connected.LocallyPathConnected

@[expose] public section

/-! # The `j`-th iterate is a covering over the complement of the marks

Let `A` contain all singular values of `f` and satisfy the forward-marking
condition. For every `j`, the endpoint map `D_j → X` restricted to the
preimage of `Aᶜ` is a covering of `Aᶜ` (`isCoveringMap_restrictPreimage_iterateMap`).
The case `j = 0` is the identity and `j = 1` is
`isCoveringMap_restrictPreimage_compl_marks`.

An arbitrary composite of coverings need not be a covering, so the proof does
not compose coverings. Over a simply connected, locally path-connected
neighbourhood `V ⊆ Aᶜ`, the inclusion of `V` is lifted one step at a time
through the single covering `f : f⁻¹(Aᶜ) → Aᶜ`. Forward invariance of `A`
keeps every intermediate lift in `Aᶜ` (`not_mem_of_totalize_iterate_not_mem`),
so the one-step lifting applies at every stage. The lifts are continuous
sections through every preimage point. With the local-homeomorphism
property, they make `V` evenly covered.

The base hypothesis `hbasis` asks for arbitrarily small simply connected,
locally path-connected open neighbourhoods inside `Aᶜ`. It holds on surfaces,
using coordinate discs. See `Thurston.PartialMap.SurfaceIterateCovering`.
-/

open Set Function Topology

namespace SurfaceDynamics.LocalMap

variable {X : Type*} [TopologicalSpace X]

/-- A local homeomorphism property of `f.map` on the source subtype gives the
same property for the totalised map on the corresponding ambient set. -/
theorem isLocalHomeomorphOn_totalize (f : LocalMap X) {U : Set X}
    (hU : IsLocalHomeomorphOn f.map (f.map ⁻¹' U)) :
    IsLocalHomeomorphOn f.totalize ((f.source : Set X) ∩ f.totalize ⁻¹' U) := by
  refine IsLocalHomeomorphOn.mk _ _ fun x hx => ?_
  obtain ⟨hxW, hxU⟩ := hx
  have hne : Nonempty f.source := ⟨⟨x, hxW⟩⟩
  have hxU' : f.map ⟨x, hxW⟩ ∈ U := by
    rw [← f.totalize_eq hxW]
    exact hxU
  obtain ⟨e, hxe, he⟩ := hU ⟨x, hxW⟩ hxU'
  let φ := f.source.openPartialHomeomorphSubtypeCoe hne
  have hφt : φ.target = (f.source : Set X) :=
    TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target f.source hne
  have hφ (y : X) (hy : y ∈ φ.target) : φ.symm y = ⟨y, by rwa [hφt] at hy⟩ :=
    Subtype.ext (φ.right_inv hy)
  refine ⟨φ.symm.trans e, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    have hxt : x ∈ φ.target := by rw [hφt]; exact hxW
    refine ⟨by rw [OpenPartialHomeomorph.symm_source]; exact hxt, ?_⟩
    show φ.symm x ∈ e.source
    rw [hφ x hxt]
    exact hxe
  · intro y hy
    rw [OpenPartialHomeomorph.trans_source] at hy
    obtain ⟨hyt, -⟩ := hy
    rw [OpenPartialHomeomorph.symm_source] at hyt
    have hyW : y ∈ f.source := by rwa [hφt] at hyt
    rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, hφ y hyt, f.totalize_eq hyW, he]

/-- The `j`-th totalised iterate is a local homeomorphism on the points of
`D_j` with unmarked endpoint. -/
theorem isLocalHomeomorphOn_totalize_iterate (f : LocalMap X) {A : Set X}
    (hA : ∀ x : f.source, (x : X) ∈ A → f.map x ∈ A)
    (hloc : IsLocalHomeomorphOn f.map (f.map ⁻¹' Aᶜ)) (j : ℕ) :
    IsLocalHomeomorphOn (f.totalize^[j]) (f.iterateDomain j ∩ (f.totalize^[j]) ⁻¹' Aᶜ) := by
  induction j with
  | zero =>
    exact (isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.1
      IsOpenEmbedding.id.isLocalHomeomorph).mono (subset_univ _)
  | succ j ih =>
    have hstep := f.isLocalHomeomorphOn_totalize hloc
    have hcomp := ih.comp (hstep.mono (s := f.iterateDomain (j + 1) ∩
        (f.totalize^[j + 1]) ⁻¹' Aᶜ) ?_) ?_
    · rwa [← Function.iterate_succ] at hcomp
    · rintro x ⟨hxD, hxA⟩
      obtain ⟨hxW, hTx⟩ := f.mem_iterateDomain_succ.1 hxD
      have hxA' : f.totalize^[j] (f.totalize x) ∉ A := by
        rwa [← Function.iterate_succ_apply]
      exact ⟨hxW, f.not_mem_of_totalize_iterate_not_mem hA hTx hxA'⟩
    · rintro x ⟨hxD, hxA⟩
      obtain ⟨-, hTx⟩ := f.mem_iterateDomain_succ.1 hxD
      have hxA' : f.totalize^[j] (f.totalize x) ∉ A := by
        rwa [← Function.iterate_succ_apply]
      exact ⟨hTx, hxA'⟩

/-- **Lifting through the `j`-th iterate.** A continuous map from a simply
connected, locally path-connected space into `Aᶜ` lifts through the endpoint
map of `D_j`, starting at any prescribed preimage of a base value. -/
theorem exists_lift_totalize_iterate (f : LocalMap X) {A : Set X}
    (hA : ∀ x : f.source, (x : X) ∈ A → f.map x ∈ A)
    (hcov : IsCoveringMapOn f.map Aᶜ)
    {T : Type*} [TopologicalSpace T] [SimplyConnectedSpace T] [LocallyPathConnectedSpace T]
    (g : C(T, X)) (hg : ∀ t, g t ∉ A) (t₀ : T) (j : ℕ) {x₀ : X}
    (hx₀ : x₀ ∈ f.iterateDomain j) (h₀ : f.totalize^[j] x₀ = g t₀) :
    ∃ s : C(T, X), s t₀ = x₀ ∧ ∀ t, s t ∈ f.iterateDomain j ∧ f.totalize^[j] (s t) = g t := by
  induction j generalizing x₀ with
  | zero => exact ⟨g, h₀.symm, fun t => ⟨by simp, rfl⟩⟩
  | succ j ih =>
    obtain ⟨hxW, hTx⟩ := f.mem_iterateDomain_succ.1 hx₀
    obtain ⟨s', hs'₀, hs'⟩ := ih hTx (by rw [← Function.iterate_succ_apply]; exact h₀)
    have hs'A : ∀ t, s' t ∈ (Aᶜ : Set X) := fun t =>
      f.not_mem_of_totalize_iterate_not_mem hA (hs' t).1 (by rw [(hs' t).2]; exact hg t)
    obtain ⟨F, ⟨hF₀, hF⟩, -⟩ := hcov.existsUnique_continuousMap_lifts s' (a₀ := t₀)
      (e₀ := ⟨x₀, hxW⟩) ((f.totalize_eq hxW).symm.trans hs'₀.symm) hs'A
    refine ⟨(ContinuousMap.mk Subtype.val continuous_subtype_val).comp F, ?_, fun t => ?_⟩
    · simp [hF₀]
    · have hT : f.totalize (F t) = s' t := by
        rw [f.totalize_eq (F t).2]
        exact congrFun hF t
      refine ⟨f.mem_iterateDomain_succ.2 ⟨(F t).2, ?_⟩, ?_⟩
      · change f.totalize (F t) ∈ f.iterateDomain j
        rw [hT]
        exact (hs' t).1
      · change f.totalize^[j + 1] (F t) = g t
        rw [Function.iterate_succ_apply, hT, (hs' t).2]

/-- **The `j`-th iterate covers the complement of the marks.** Assume that `A`
contains the singular values and is forward invariant, and that `f.map` is
continuous. Assume that every unmarked point has a simply connected, locally
path-connected open neighbourhood avoiding `A`. Then the endpoint map of `D_j`
is a covering over `Aᶜ`. -/
theorem isCoveringMapOn_iterateMap [T2Space X] (f : LocalMap X) {A : Set X}
    (hf : Continuous f.map) (hsing : f.singularValues ⊆ A)
    (hA : ∀ x : f.source, (x : X) ∈ A → f.map x ∈ A)
    (hbasis : ∀ x ∉ A, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ Aᶜ ∧
      IsSimplyConnected V ∧ LocallyPathConnectedSpace V) (j : ℕ) :
    IsCoveringMapOn (f.iterateMap j) Aᶜ := by
  have hcov : IsCoveringMapOn f.map Aᶜ :=
    f.isCoveringMapOn_compl_singularValues.mono (compl_subset_compl.2 hsing)
  have hD : IsOpen (f.iterateDomain j) := f.isOpen_iterateDomain hf j
  have hcont : Continuous (f.iterateMap j) := f.continuous_iterateMap hf j
  have hloc : IsLocalHomeomorphOn (f.iterateMap j) (f.iterateMap j ⁻¹' Aᶜ) := by
    have h1 := f.isLocalHomeomorphOn_totalize_iterate hA hcov.isLocalHomeomorphOn j
    have h2 : IsLocalHomeomorphOn (Subtype.val : f.iterateDomain j → X)
        (f.iterateMap j ⁻¹' Aᶜ) :=
      (isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.1
        hD.isOpenEmbedding_subtypeVal.isLocalHomeomorph).mono (subset_univ _)
    exact h1.comp h2 fun x hx => ⟨x.2, hx⟩
  intro x hx
  obtain ⟨V, hVo, hxV, hVA, hVsc, hVlpc⟩ := hbasis x hx
  have : SimplyConnectedSpace V := hVsc
  have := hVlpc
  apply FunctionTheory.isEvenlyCovered_of_sections hVo hcont
    (hloc.mono (preimage_mono hVA)) _ hxV
  intro e he
  obtain ⟨s, hs₀, hs⟩ := f.exists_lift_totalize_iterate hA hcov
    ⟨Subtype.val, continuous_subtype_val⟩ (fun t => hVA t.2) ⟨_, he⟩ j e.2 rfl
  refine ⟨⟨fun t => ⟨s t, (hs t).1⟩, s.continuous.subtype_mk _⟩, fun t => (hs t).2,
    fun _ => Subtype.ext hs₀⟩

/-- The restriction of the `j`-th endpoint map to the preimage of `Aᶜ` is a
covering map onto `Aᶜ`. -/
theorem isCoveringMap_restrictPreimage_iterateMap [T2Space X] (f : LocalMap X) {A : Set X}
    (hf : Continuous f.map) (hsing : f.singularValues ⊆ A)
    (hA : ∀ x : f.source, (x : X) ∈ A → f.map x ∈ A)
    (hbasis : ∀ x ∉ A, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ Aᶜ ∧
      IsSimplyConnected V ∧ LocallyPathConnectedSpace V) (j : ℕ) :
    IsCoveringMap ((Aᶜ).restrictPreimage (f.iterateMap j)) :=
  (f.isCoveringMapOn_iterateMap hf hsing hA hbasis j).isCoveringMap_restrictPreimage

end SurfaceDynamics.LocalMap
