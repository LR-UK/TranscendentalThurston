module

public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Topology.ContinuousOn

@[expose] public section

/-! # Partial maps on surfaces: the donor declarations used by this project

Exact copies of the few declarations of BoundedWandering (Lasse Rempe, Apache-2.0,
commit `6e306deb8169e834e9cc6662160c70231a7e2a83`) on which `Thurston` depends, ported
to Lean v4.36.0 / Mathlib `v4.36.0`. Names and namespaces are unchanged. Sources:

* `EremenkoLyubichConstant/CoveringSections.lean`: `FunctionTheory.isCoveringMap_of_global_sections`,
  `isLocalHomeomorph_restrictPreimage`, `isEvenlyCovered_of_sections`;
* `BoundedWanderingDomains/Surfaces/MapSingularValues.lean`: `SurfaceDynamics.Map.regularValues`,
  `singularValues` and two lemmas;
* `BoundedWanderingDomains/Surfaces/LocalDynamics.lean`: `SurfaceDynamics.LocalMap` with `step`,
  `iterate`, `iterate_zero`, `iterate_succ`, `regularValues`, `singularValues` and their
  elementary lemmas (the normality material of that file is not needed and is omitted);
* `BoundedWanderingDomains/Surfaces/SurfaceSingularCovering.lean`: both theorems;
* `BoundedWanderingDomains/Surfaces/LocalMapTotalization.lean`: `totalize`, `totalize_eq`,
  `continuousOn_totalize`.

See `docs/PROVENANCE.md`.
-/

open Set Function Topology Filter

namespace FunctionTheory

/-- A local homeomorphism over a connected base is a covering if every point lies on a
global continuous section. No indexing or quotient of inverse branches is needed. -/
theorem isCoveringMap_of_global_sections
    {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] [T2Space E]
    [PreconnectedSpace X] {f : E → X} (hf : IsLocalHomeomorph f)
    (hs : ∀ e : E, ∃ s : C(X, E), f ∘ s = id ∧ s (f e) = e) :
    IsCoveringMap f := by
  classical
  let I := {s : C(X, E) // f ∘ s = id}
  let : TopologicalSpace I := ⊥
  let : DiscreteTopology I := ⟨rfl⟩
  let ev : X × I → E := fun p ↦ p.2.1 p.1
  have hsec (s : I) : IsOpenEmbedding (s.1 : X → E) :=
    hf.isOpenEmbedding_of_comp (by rw [s.2]; exact IsOpenEmbedding.id) s.1.continuous
  have hcont : Continuous ev := continuous_prod_of_discrete_right.mpr fun s ↦ s.1.continuous
  have hopen : IsOpenMap ev := isOpenMap_prod_of_discrete_right.mpr fun s ↦ (hsec s).isOpenMap
  have hbij : Bijective ev := by
    constructor
    · rintro ⟨x, s⟩ ⟨y, t⟩ h
      have hxy : x = y := by
        have h' := congrArg f h
        change f (s.1 x) = f (t.1 y) at h'
        exact (congrFun s.2 x).symm.trans (h'.trans (congrFun t.2 y))
      subst y
      have hst : (s.1 : X → E) = t.1 :=
        (T2Space.isSeparatedMap f).eq_of_comp_eq hf.isLocallyInjective
          s.1.continuous t.1.continuous (s.2.trans t.2.symm) x h
      exact Prod.ext rfl (Subtype.ext (ContinuousMap.coe_injective hst))
    · intro e
      obtain ⟨s, hsf, hse⟩ := hs e
      exact ⟨(f e, ⟨s, hsf⟩), hse⟩
  let H : X × I ≃ₜ E := (Equiv.ofBijective ev hbij).toHomeomorphOfContinuousOpen hcont hopen
  intro x
  apply IsEvenlyCovered.to_isEvenlyCovered_preimage (I := I)
  refine ⟨inferInstance, univ, mem_univ _, isOpen_univ, by simp, ?_, ?_⟩
  · exact (Homeomorph.Set.univ E).trans (H.symm.trans
      ((Homeomorph.Set.univ X).symm.prodCongr (Homeomorph.refl I)))
  · intro e
    change (H.symm e.1).1 = f e.1
    have he := H.apply_symm_apply e.1
    have hproj := congrFun (H.symm e.1).2.2 (H.symm e.1).1
    change f (ev (H.symm e.1)) = (H.symm e.1).1 at hproj
    rw [show ev (H.symm e.1) = e.1 from he] at hproj
    exact hproj.symm

/-- Restricting a local homeomorphism to the full preimage of an open set preserves
the local homeomorphism property. -/
theorem isLocalHomeomorph_restrictPreimage
    {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {f : E → X} {U : Set X} (hU : IsOpen U) (hc : Continuous f)
    (hf : IsLocalHomeomorphOn f (f ⁻¹' U)) :
    IsLocalHomeomorph (U.restrictPreimage f) := by
  have hi := (hU.preimage hc).isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have hcomp : IsLocalHomeomorph (f ∘ (Subtype.val : (f ⁻¹' U) → E)) :=
    isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr <|
      hf.comp hi.isLocalHomeomorphOn (fun x _ ↦ x.2)
  change IsLocalHomeomorph ((Subtype.val : U → X) ∘ U.restrictPreimage f) at hcomp
  exact hcomp.of_comp hU.isOpenEmbedding_subtypeVal.isLocalHomeomorph
    ((hc.comp continuous_subtype_val).subtype_mk fun x ↦ x.2)

/-- A connected open neighborhood is evenly covered if every preimage point lies on
a continuous inverse branch defined on that entire neighborhood. -/
theorem isEvenlyCovered_of_sections
    {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] [T2Space E]
    {f : E → X} {U : Set X} [PreconnectedSpace U]
    (hU : IsOpen U) (hc : Continuous f) (hf : IsLocalHomeomorphOn f (f ⁻¹' U))
    (hs : ∀ e, f e ∈ U → ∃ s : C(U, E),
      (∀ x, f (s x) = x) ∧ ∀ h : f e ∈ U, s ⟨f e, h⟩ = e)
    {x : X} (hx : x ∈ U) : IsEvenlyCovered f x (f ⁻¹' {x}) := by
  have hcover : IsCoveringMap (U.restrictPreimage f) := by
    apply isCoveringMap_of_global_sections (isLocalHomeomorph_restrictPreimage hU hc hf)
    intro e
    obtain ⟨s, hsf, hse⟩ := hs e e.2
    have hmem (x : U) : s x ∈ f ⁻¹' U := by
      change f (s x) ∈ U
      rw [hsf]
      exact x.2
    refine ⟨⟨fun x ↦ ⟨s x, hmem x⟩,
      s.continuous.subtype_mk hmem⟩, ?_, ?_⟩
    · funext x
      exact Subtype.ext (hsf x)
    · exact Subtype.ext (hse e.2)
  exact (IsCoveringMapOn.of_isCoveringMap_restrictPreimage U hU (hU.preimage hc) hcover) x hx

end FunctionTheory

namespace SurfaceDynamics.Map

variable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]

/-- A regular value has a neighbourhood over which the map is a covering;
the covering is allowed to have no sheets. -/
def regularValues (g : A → B) : Set B :=
  {y | ∃ V : Set B, IsOpen V ∧ y ∈ V ∧ IsCoveringMapOn g V}

/-- Singular values are the obstruction to locally being a covering. -/
def singularValues (g : A → B) : Set B := (regularValues g)ᶜ

theorem singularValues_subset_closure_range (g : A → B) :
    singularValues g ⊆ closure (range g) := by
  intro y hy
  by_contra hn
  apply hy
  refine ⟨(closure (range g))ᶜ, isClosed_closure.isOpen_compl, hn, ?_⟩
  intro z hz
  exact (IsEvenlyCovered.of_preimage_eq_empty (f := g) Empty
    (isClosed_closure.isOpen_compl.mem_nhds hz)
    (Set.eq_empty_of_forall_notMem fun a ha => ha (subset_closure (mem_range_self a)))).to_isEvenlyCovered_preimage

/-- A regular value which is approached by image points has a preimage. -/
theorem mem_range_of_regular_of_mem_closure (g : A → B) {y : B}
    (hr : y ∈ regularValues g) (hc : y ∈ closure (range g)) : y ∈ range g := by
  obtain ⟨V, _, hyV, hcov⟩ := hr
  obtain ⟨_, W, hyW, hW, _, e, _⟩ := hcov y hyV
  obtain ⟨b, hbW, hb⟩ := mem_closure_iff.mp hc W hW hyW
  obtain ⟨a, rfl⟩ := hb
  exact ⟨(e ⟨a, hbW⟩).2, (e ⟨a, hbW⟩).2.property⟩

end SurfaceDynamics.Map

namespace SurfaceDynamics

variable {X : Type*} [TopologicalSpace X]

/-- A local map, with the open source supplied explicitly. -/
structure LocalMap (X : Type*) [TopologicalSpace X] where
  source : TopologicalSpace.Opens X
  map : source → X

namespace LocalMap

/-- One step of local iteration, undefined outside the source. -/
noncomputable def step (f : LocalMap X) (x : X) : Option X := by
  classical
  exact if h : x ∈ f.source then some (f.map ⟨x, h⟩) else none

/-- Partial iterates. No value is assigned to the original map outside its source. -/
noncomputable def iterate (f : LocalMap X) : ℕ → X → Option X
  | 0, x => some x
  | n + 1, x => (f.step x).bind (f.iterate n)

@[simp] theorem iterate_zero (f : LocalMap X) (x : X) : f.iterate 0 x = some x := rfl

@[simp] theorem iterate_succ (f : LocalMap X) (n : ℕ) (x : X) (hx : x ∈ f.source) :
    f.iterate (n+1) x = f.iterate n (f.map ⟨x,hx⟩) := by
  simp [iterate, step, hx]

/-- Regular values allow covering neighbourhoods with no sheets. -/
def regularValues (f : LocalMap X) : Set X :=
  Map.regularValues f.map

def singularValues (f : LocalMap X) : Set X := (f.regularValues)ᶜ

theorem isOpen_regularValues (f : LocalMap X) : IsOpen f.regularValues := by
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨W, hW, hy, hcov⟩
  exact mem_of_superset (hW.mem_nhds hy) (fun z hz => ⟨W,hW,hz,hcov⟩)

theorem isClosed_singularValues (f : LocalMap X) : IsClosed f.singularValues :=
  f.isOpen_regularValues.isClosed_compl

theorem singularValues_subset_closure_range (f : LocalMap X) :
    f.singularValues ⊆ closure (range f.map) :=
  Map.singularValues_subset_closure_range f.map

theorem mem_range_of_regular_of_mem_closure (f : LocalMap X) {y : X}
    (hr : y ∈ f.regularValues) (hc : y ∈ closure (range f.map)) : y ∈ range f.map :=
  Map.mem_range_of_regular_of_mem_closure f.map hr hc

end LocalMap

end SurfaceDynamics

namespace SurfaceDynamics.LocalMap

variable {X : Type*} [TopologicalSpace X]

/-- By the local definition of regular values, a local surface map is a
covering over the whole complement of its singular-value set. -/
theorem isCoveringMapOn_compl_singularValues (f : LocalMap X) :
    IsCoveringMapOn f.map f.singularValuesᶜ := by
  intro y hy
  have hy' : y ∈ f.regularValues := by
    simpa only [singularValues, compl_compl] using hy
  obtain ⟨W, _hW, hyW, hcov⟩ := hy'
  exact hcov y hyW

/-- Restricting the source to the preimage of any set of regular values
produces a genuine covering of that target subtype. -/
theorem isCoveringMap_restrictPreimage_regular (f : LocalMap X)
    (S : Set X) (hS : S ⊆ f.regularValues) :
    IsCoveringMap (S.restrictPreimage f.map) := by
  apply IsCoveringMapOn.isCoveringMap_restrictPreimage
  exact f.isCoveringMapOn_compl_singularValues.mono (by
    simpa only [singularValues, compl_compl] using hS)

/-- Extend a local map by the identity outside its source.  Only its values on
the source are used. -/
noncomputable def totalize (f : LocalMap X) (x : X) : X := by
  classical
  exact if hx : x ∈ f.source then f.map ⟨x, hx⟩ else x

theorem totalize_eq (f : LocalMap X) {x : X} (hx : x ∈ f.source) :
    f.totalize x = f.map ⟨x, hx⟩ := by
  simp [totalize, hx]

theorem continuousOn_totalize (f : LocalMap X) (hf : Continuous f.map) :
    ContinuousOn f.totalize f.source := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert hf using 1
  funext x
  exact f.totalize_eq x.property

end SurfaceDynamics.LocalMap
