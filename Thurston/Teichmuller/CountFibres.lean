module

public import Thurston.Teichmuller.WeylDescent
public import TauCeti.Analysis.Complex.RiemannSurface.LocalDegree
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Topology.DiscreteSubset

@[expose] public section

/-! # Countability of `W ∩ f⁻¹(A)` (input `hcount` of the descent theorem)

The maintainer decided (2026-11-26) to derive `hcount`: "IsMarkedPullback gives holomorphy on all
of the marked image of `W`, including points over `A`. Nonconstancy on each component gives
discrete fibres by isolated zeros in charts. Each fibre is countable by second countability."

* `isDiscrete_source_inter_fibre_of_isMarkedPullback`: if `f` is not locally constant at any point
  of `W`, then each fibre `W ∩ f⁻¹{a}` is discrete. The map `φ ∘ f ∘ ψ⁻¹` is holomorphic on
  `ψ(W)` and not locally constant, so its fibres are isolated (Tau Ceti,
  `RiemannSurface.exists_nhds_localMultiplicity_fiber_sum`).
* `countable_source_inter_preimage_of_isMarkedPullback`: for countable `A` and compact `S`,
  `W ∩ f⁻¹(A)` is countable. A compact surface is second countable, hence hereditarily Lindelöf,
  and a discrete Lindelöf set is countable.
* `not_eventuallyConst_totalize_of_isOpenMap`: an open map is nowhere locally constant, since a
  Riemann surface has no open singletons.
* `MarkedStructure.Equiv.of_isMarkedPullback_of_isOpenMap`: the descent theorem with `hcount`
  replaced by openness of `f`.

**Standing assumption (maintainer, 2026-11-26): `f` is an open map** (`IsOpenMap f.map`). For
holomorphic maps this is the same as being nowhere locally constant. The fibre lemmas are stated
with the weaker `¬ EventuallyConst f.totalize (𝓝 x)` for `x ∈ W`, which does not depend on the
marking.
-/

universe u

open Set Filter Topology TauCeti SurfaceDynamics
open scoped Manifold ContDiff

namespace Thurston

variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- **Discrete fibres.** If `m'` is a marked pullback of `m` under `f` and `f` is nowhere locally
constant on `W`, every fibre `W ∩ f⁻¹{a}` is discrete. -/
theorem isDiscrete_source_inter_fibre_of_isMarkedPullback {f : LocalMap S}
    {m m' : MarkedStructure S} (hpb : IsMarkedPullback f m m')
    (hnc : ∀ x ∈ (f.source : Set S), ¬ EventuallyConst f.totalize (𝓝 x)) (a : S) :
    IsDiscrete ((f.source : Set S) ∩ f.totalize ⁻¹' {a}) := by
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  rintro x ⟨hxW, hxa⟩
  set ψ := m'.marking with hψ
  set φ := m.marking with hφ
  set G : m'.carrier → m.carrier := φ ∘ f.totalize ∘ ψ.symm with hG
  have hWo : IsOpen (ψ '' (f.source : Set S)) := ψ.isOpenMap _ f.source.isOpen
  have hz : ψ x ∈ ψ '' (f.source : Set S) := mem_image_of_mem _ hxW
  have hdiff : ∀ᶠ y in 𝓝 (ψ x), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G y := by
    filter_upwards [hWo.mem_nhds hz] with y hy
    exact (hpb.1 y hy).mdifferentiableAt (hWo.mem_nhds hy)
  have hGψ : φ.symm ∘ G ∘ ψ = f.totalize := by
    funext y
    simp [hG]
  have hne : ¬ EventuallyConst G (𝓝 (ψ x)) := by
    intro hc
    apply hnc x hxW
    have h1 : EventuallyConst (φ.symm ∘ G ∘ ψ) (𝓝 x) :=
      (hc.comp_tendsto (ψ.continuous.tendsto x)).comp _
    rwa [hGψ] at h1
  obtain ⟨U, hU, -, -, -, hfib, -⟩ :=
    RiemannSurface.exists_nhds_localMultiplicity_fiber_sum hdiff hne univ_mem
  refine ⟨ψ ⁻¹' interior U ∩ (f.source : Set S),
    (isOpen_interior.preimage ψ.continuous).inter f.source.isOpen, ?_⟩
  ext y
  simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
  constructor
  · rintro ⟨⟨hyU, -⟩, -, hya⟩
    have hmem : ψ y ∈ G ⁻¹' {G (ψ x)} ∩ U := by
      refine ⟨?_, interior_subset hyU⟩
      simp only [mem_preimage, mem_singleton_iff, hG, Function.comp_apply,
        Homeomorph.symm_apply_apply]
      rw [mem_singleton_iff.1 hya, mem_singleton_iff.1 hxa]
    rw [hfib] at hmem
    exact ψ.injective hmem
  · rintro rfl
    exact ⟨⟨mem_interior_iff_mem_nhds.2 hU, hxW⟩,
      hxW, hxa⟩

/-- **`hcount`.** For countable `A` on a compact surface, `W ∩ f⁻¹(A)` is countable when `f` is
nowhere locally constant on `W` and has a marked pullback. -/
theorem countable_source_inter_preimage_of_isMarkedPullback [CompactSpace S] {A : Set S}
    (hA : A.Countable) {f : LocalMap S} {m m' : MarkedStructure S}
    (hpb : IsMarkedPullback f m m')
    (hnc : ∀ x ∈ (f.source : Set S), ¬ EventuallyConst f.totalize (𝓝 x)) :
    ((f.source : Set S) ∩ f.totalize ⁻¹' A).Countable := by
  have : SecondCountableTopology S := ChartedSpace.secondCountable_of_sigmaCompact ℂ S
  have heq : (f.source : Set S) ∩ f.totalize ⁻¹' A =
      ⋃ a ∈ A, (f.source : Set S) ∩ f.totalize ⁻¹' {a} := by
    ext x
    simp
  rw [heq]
  exact hA.biUnion fun a _ => (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
    (isDiscrete_source_inter_fibre_of_isMarkedPullback hpb hnc a)

/-- A Riemann surface has no open singletons: a chart would make a point of `ℂ` open. -/
theorem not_isOpen_singleton_of_chartedSpace {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] (a : X) : ¬ IsOpen ({a} : Set X) := by
  intro h
  have := (chartAt ℂ a).isOpen_image_of_subset_source h
    (singleton_subset_iff.2 (mem_chart_source ℂ a))
  rw [image_singleton] at this
  exact not_isOpen_singleton _ this

/-- **An open local map is nowhere locally constant** on its source. -/
theorem not_eventuallyConst_totalize_of_isOpenMap {f : LocalMap S} (hopen : IsOpenMap f.map)
    {x : S} (hx : x ∈ (f.source : Set S)) : ¬ EventuallyConst f.totalize (𝓝 x) := by
  intro hc
  have : Nonempty S := ⟨x⟩
  obtain ⟨a, ha⟩ := eventuallyConst_iff_exists_eventuallyEq.1 hc
  obtain ⟨N, hNa, hNo, hxN⟩ := eventually_nhds_iff.1 ha
  set P : Set f.source := Subtype.val ⁻¹' N with hPdef
  have hP : IsOpen P := hNo.preimage continuous_subtype_val
  have himg : f.map '' P = {a} := by
    apply Subset.antisymm
    · rintro _ ⟨y, hy, rfl⟩
      rw [mem_singleton_iff, show f.map y = f.totalize y from (f.totalize_eq y.2).symm]
      exact hNa _ hy
    · rintro _ rfl
      refine ⟨⟨x, hx⟩, hxN, ?_⟩
      rw [← f.totalize_eq hx]
      exact hNa _ hxN
  exact not_isOpen_singleton_of_chartedSpace a (himg ▸ hopen P hP)

/-- **`hcount` for an open map.** -/
theorem countable_source_inter_preimage_of_isOpenMap [CompactSpace S] {A : Set S}
    (hA : A.Countable) {f : LocalMap S} (hopen : IsOpenMap f.map) {m m' : MarkedStructure S}
    (hpb : IsMarkedPullback f m m') :
    ((f.source : Set S) ∩ f.totalize ⁻¹' A).Countable :=
  countable_source_inter_preimage_of_isMarkedPullback hA hpb
    fun _ hx => not_eventuallyConst_totalize_of_isOpenMap hopen hx

/-- **Descent of the marked pullback** for an open map `f` (standing assumption), with `hcount`
derived. -/
theorem MarkedStructure.Equiv.of_isMarkedPullback_of_isOpenMap
    [T2Space S] [CompactSpace S] [IsManifold 𝓘(ℂ) ω S] {A : Set S} (hA : A.Finite)
    (f : LocalMap S) (hf : Continuous f.map) (hsing : f.singularValues ⊆ A)
    (hfwd : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    (hopen : IsOpenMap f.map)
    {m₁ m₂ m₁' m₂' : MarkedStructure S} (h₁₂ : MarkedStructure.Equiv A m₁ m₂)
    (hpb₁ : IsMarkedPullback f m₁ m₁') (hpb₂ : IsMarkedPullback f m₂ m₂')
    (hhypX : IsHyperbolicCompl (m₁.marking '' A))
    (hhypY : ∀ p ∈ frontier (pbDomain f A m₁'), ∃ B : Set m₁'.carrier,
      p ∉ B ∧ Disjoint (pbDomain f A m₁') B ∧ IsHyperbolicCompl B) :
    MarkedStructure.Equiv A m₁' m₂' :=
  MarkedStructure.Equiv.of_isMarkedPullback' hA f hf hsing hfwd
    (countable_source_inter_preimage_of_isOpenMap hA.countable hopen hpb₁)
    h₁₂ hpb₁ hpb₂ hhypX hhypY

/-- **Descent of the marked pullback** for an open map `f`, with hyperbolicity in the form of disc
covers (the form produced by Li–Zhong's uniformisation). -/
theorem MarkedStructure.Equiv.of_isMarkedPullback_of_isOpenMap_disc
    [T2Space S] [CompactSpace S] [IsManifold 𝓘(ℂ) ω S] {A : Set S} (hA : A.Finite)
    (f : LocalMap S) (hf : Continuous f.map) (hsing : f.singularValues ⊆ A)
    (hfwd : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    (hopen : IsOpenMap f.map)
    {m₁ m₂ m₁' m₂' : MarkedStructure S} (h₁₂ : MarkedStructure.Equiv A m₁ m₂)
    (hpb₁ : IsMarkedPullback f m₁ m₁') (hpb₂ : IsMarkedPullback f m₂ m₂')
    (hπX : ∃ π : ℂ → m₁.carrier, MS.IsHoloDiscCover (m₁.marking '' A) π)
    (hfront : (∀ p ∈ frontier (pbDomain f A m₁'), ∃ (B : Set m₁'.carrier)
        (πp : ℂ → m₁'.carrier), p ∉ B ∧ Disjoint (pbDomain f A m₁') B ∧ MS.IsHoloDiscCover B πp) ∨
      ∀ p ∈ frontier (pbDomain f A m₁'), ∀ᶠ y in 𝓝[≠] p, y ∈ pbDomain f A m₁') :
    MarkedStructure.Equiv A m₁' m₂' :=
  MarkedStructure.Equiv.of_isMarkedPullback_disc hA f hf hsing hfwd
    (countable_source_inter_preimage_of_isOpenMap hA.countable hopen hpb₁) weylDescentProperty
    h₁₂ hpb₁ hpb₂ hπX hfront

end Thurston
