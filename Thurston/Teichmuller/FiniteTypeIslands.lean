module

public import Thurston.Teichmuller.DiscreteMarkedPullbackHyp
public import Thurston.Obstruction.SmallMarkedSphereCover

@[expose] public section

/-! # The finite-type islands property and infinite regular fibres -/

open Set Function Filter Topology SurfaceDynamics
open scoped Manifold ContDiff
noncomputable section
namespace Thurston

universe u

/-- At an isolated boundary point of an open domain, the map has
no limit in its target. Values assigned outside the domain do not
affect the condition. -/
def HasNoIsolatedRemovableSingularities
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (W : Set X) (g : X → Y) : Prop :=
  ∀ x ∈ frontier W, W ∈ 𝓝[≠] x → ∀ y, ¬ Tendsto g (𝓝[≠] x) (𝓝 y)

/-- The point version of Epstein's islands property for holomorphic
finite-type maps. An island over a disk about a regular value gives
a preimage of that value in each neighbourhood of a component's
boundary point. The finite set of marks may include extra regular
values. Epstein, *Towers of finite type complex analytic maps*,
Proposition 9, p. 88. -/
def HasFiniteTypeIslands
    (S : Type u) [TopologicalSpace S] [ChartedSpace ℂ S] : Prop :=
  ∀ (m : MarkedStructure S) (W : TopologicalSpace.Opens m.carrier)
    (g : m.carrier → S) (A : Finset S),
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g W →
    IsOpenMap (fun x : W => g x) →
    HasNoIsolatedRemovableSingularities W g →
    IsCoveringMap (fun x : ↥((W : Set m.carrier) ∩ g ⁻¹' (A : Set S)ᶜ) =>
      (⟨g x, x.2.2⟩ : ↥((A : Set S)ᶜ))) →
    ∀ x₀ ∈ (W : Set m.carrier), ∀ p ∈ frontier (connectedComponentIn (W : Set m.carrier) x₀),
      ∀ y ∉ (A : Set S), p ∈ closure {x | x ∈ connectedComponentIn (W : Set m.carrier) x₀ ∧ g x = y}

/-- Each component of a nonempty proper open domain has a boundary
point that is outside the component. -/
theorem exists_frontier_connectedComponentIn_of_open_proper
    {X : Type*} [TopologicalSpace X] [ConnectedSpace X] [LocallyConnectedSpace X]
    {W : Set X} (hW : IsOpen W) (hProper : W ≠ univ) {x : X} (hx : x ∈ W) :
    ∃ p ∈ frontier (connectedComponentIn W x), p ∉ connectedComponentIn W x := by
  have ho := hW.connectedComponentIn (x := x)
  have hNe : connectedComponentIn W x ≠ univ :=
    fun he => hProper (eq_univ_of_univ_subset (he ▸ connectedComponentIn_subset W x))
  obtain ⟨p, hp⟩ := (nonempty_frontier_iff.2 ⟨⟨x, mem_connectedComponentIn hx⟩, hNe⟩ :
    (frontier (connectedComponentIn W x)).Nonempty)
  exact ⟨p, hp, fun hin => hp.2 (ho.interior_eq.symm ▸ hin)⟩

/-- An accumulation of the fibre on the boundary of a domain
forces infinitely many preimages in the domain. -/
theorem infinite_fibre_of_boundary_accumulation
    {X Y : Type*} [TopologicalSpace X] [T1Space X] {g : X → Y}
    {U : Set X} {p : X} {y : Y} (hp : p ∉ U)
    (h : p ∈ closure {x | x ∈ U ∧ g x = y}) :
    {x | x ∈ U ∧ g x = y}.Infinite := by
  intro hf
  rw [hf.isClosed.closure_eq] at h
  exact hp h.1

/-- The no-removable-puncture condition is invariant under a source homeomorphism. -/
theorem HasNoIsolatedRemovableSingularities.comp_homeomorph
    {X X' Y : Type*} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y]
    {W : Set X} {g : X → Y} (h : HasNoIsolatedRemovableSingularities W g)
    (e : X ≃ₜ X') : HasNoIsolatedRemovableSingularities (e '' W) (g ∘ e.symm) := by
  intro x hp hn y hy
  obtain ⟨p, rfl⟩ := e.surjective x
  have hf := e.map_punctured_nhds_eq p
  have hp' : p ∈ frontier W := by
    rw [← e.image_frontier] at hp
    exact e.injective.mem_set_image.mp hp
  have hn' : W ∈ 𝓝[≠] p := by
    rw [← hf] at hn
    simpa only [Filter.mem_map, e.injective.preimage_image] using hn
  apply h p hp' hn' y
  have he : Tendsto e (𝓝[≠] p) (𝓝[≠] e p) := hf.le
  simpa only [Function.comp_assoc, Homeomorph.symm_comp_self, Function.comp_id] using hy.comp he

/-- After straightening the complex structure on the source, the
classical islands property yields infinite fibres in every original
domain component. -/
theorem infinite_fibres_of_finiteType_islands
    {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] [CompactSpace S]
    {f : LocalMap S} {A : Finset S}
    (hProper : (f.source : Set S) ≠ univ)
    (hOpen : IsOpenMap f.map)
    (hRem : HasNoIsolatedRemovableSingularities f.source f.totalize)
    (hSing : f.singularValues ⊆ (A : Set S))
    (hI : HasFiniteTypeIslands S)
    (m : MarkedStructure S) (hm : IsMarkedPullback f (MarkedStructure.base S) m) :
    ∀ x₀ ∈ (f.source : Set S), ∀ y ∉ (A : Set S),
      {x | x ∈ connectedComponentIn (f.source : Set S) x₀ ∧ f.totalize x = y}.Infinite := by
  let e := m.marking
  let W : TopologicalSpace.Opens m.carrier := ⟨e '' (f.source : Set S), e.isOpenMap _ f.source.isOpen⟩
  let g := f.totalize ∘ e.symm
  have hHol : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g W := hm.1
  let J : f.source ≃ₜ W := e.subtype (fun x => by
    change x ∈ (f.source : Set S) ↔ e x ∈ e '' (f.source : Set S)
    exact e.injective.mem_set_image.symm)
  have hGOpen : IsOpenMap (fun x : W => g x) := by
    have he : (fun x : W => g x) = f.map ∘ J.symm :=
      funext fun x => f.totalize_eq (J.symm x).2
    rw [he]
    exact hOpen.comp J.symm.isOpenMap
  have hRem' : HasNoIsolatedRemovableSingularities W g := hRem.comp_homeomorph e
  let V : Set m.carrier := (W : Set m.carrier) ∩ g ⁻¹' (A : Set S)ᶜ
  have hV (x : S) : e x ∈ V ↔ x ∈ regDomain f (A : Set S) := by
    change e x ∈ e '' (f.source : Set S) ∧ f.totalize (e.symm (e x)) ∉ (A : Set S) ↔ _
    rw [e.symm_apply_apply, e.injective.mem_set_image]
    rfl
  let E := e.subtype (fun x => (hV x).symm)
  have hp : IsCoveringMap (fun x : V => (⟨g x, x.2.2⟩ : ↥((A : Set S)ᶜ))) := by
    have he : (fun x : V => (⟨g x, x.2.2⟩ : ↥((A : Set S)ᶜ))) =
        (fun x : regDomain f (A : Set S) => (⟨f.totalize x, x.2.2⟩ : ↥((A : Set S)ᶜ))) ∘ E.symm := by
      funext x
      rfl
    rw [he]
    exact (isCoveringMap_regularDomain_endpoint f hSing).comp_homeomorph E.symm
  have hWproper : (W : Set m.carrier) ≠ univ := by
    intro he
    apply hProper
    apply eq_univ_of_univ_subset
    intro x _
    apply e.injective.mem_set_image.mp
    change e x ∈ (W : Set m.carrier)
    rw [he]
    trivial
  let : ConnectedSpace m.carrier := e.surjective.connectedSpace e.continuous
  let : LocallyConnectedSpace m.carrier := ChartedSpace.locallyConnectedSpace ℂ _
  intro x₀ hx₀ y hy
  have hxW : e x₀ ∈ (W : Set m.carrier) := mem_image_of_mem _ hx₀
  obtain ⟨p, hpF, hpout⟩ := exists_frontier_connectedComponentIn_of_open_proper W.isOpen hWproper hxW
  have hInf := infinite_fibre_of_boundary_accumulation hpout (hI m W g A hHol hGOpen hRem' hp (e x₀) hxW p hpF y hy)
  have hImage : {z | z ∈ connectedComponentIn (W : Set m.carrier) (e x₀) ∧ g z = y} =
      e '' {x | x ∈ connectedComponentIn (f.source : Set S) x₀ ∧ f.totalize x = y} := by
    change {z | z ∈ connectedComponentIn (e '' (f.source : Set S)) (e x₀) ∧ g z = y} = _
    rw [← e.image_connectedComponentIn hx₀]
    ext z
    obtain ⟨x, rfl⟩ := e.surjective z
    simp only [mem_setOf_eq, e.injective.mem_set_image, g, Function.comp_apply, e.symm_apply_apply]
  rw [hImage] at hInf
  exact hInf.of_image

end Thurston

