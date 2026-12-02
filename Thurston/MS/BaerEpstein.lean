module

public import Thurston.MS.D2
public import Thurston.MS.LiftHomotopy
public import Thurston.Teichmuller.CountFibres
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Baire.LocallyCompactRegular

@[expose] public section

/-! # Homotopic on `X ∖ A` implies isotopic relative to `A` (Baer–Epstein, QC form)

**Theorem** (`isotopicToIdRel_of_homotopic`). Let `X` be a compact Riemann surface, `A ⊂ X`
finite, and `π` a holomorphic disc covering of `X ∖ A`. Suppose every point of `A` admits a
comparison disc covering. Let `h : X → X` be a `K`-quasiconformal homeomorphism preserving
`X ∖ A`, and suppose `h|X∖A` is homotopic to the identity through maps `X ∖ A → X ∖ A`. Then `h`
is isotopic to the identity **relative to `A`**. In particular `h` fixes every point of `A`.

**Proof.** `hasDeckLift_of_homotopic` gives the deck-equivariant lift. Then apply D2
(`exists_qc_ambientIsotopy_of_hasDeckLift`) with `Y = X`, `U = X ∖ A` and `g = id`. The ambient
isotopy `Φ` it produces is the identity on `A` at all times, and `Φ₁ = h` on `X ∖ A`. `X ∖ A` is
dense (Baire; a Riemann surface has no open points), so `Φ₁ = h`.

This is step 1 of `docs/BRIDGE-PLAN.md`. It identifies Li–Zhong's homotopy-based equivalence of
punctured marked surfaces with our isotopy-rel-`A` equivalence.
-/

open Set Filter Topology TauCeti unitInterval
open scoped Manifold ContDiff

noncomputable section

namespace Thurston.MS

/-- The complement of a finite set in a compact Riemann surface is dense. -/
theorem dense_compl_of_finite {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace ℂ X] {A : Set X} (hA : A.Finite) : Dense Aᶜ := by
  have h : Aᶜ = ⋂ a ∈ A, ({a}ᶜ : Set X) := by
    ext x
    simp only [mem_compl_iff, mem_iInter, mem_singleton_iff]
    exact ⟨fun hx a ha hxa => hx (hxa ▸ ha), fun hx hxA => hx x hxA rfl⟩
  rw [h]
  exact dense_biInter_of_isOpen (fun a _ => isOpen_compl_singleton) hA.countable
    fun a _ => dense_compl_singleton_iff_not_open.2 (not_isOpen_singleton_of_chartedSpace a)

/-- The identity of an open subset is a covering map onto itself. -/
theorem isCoveringMap_restrict_id {X : Type*} [TopologicalSpace X] [T2Space X] (s : Set X) :
    IsCoveringMap (MapsTo.restrict (id : X → X) s s (mapsTo_id s)) := by
  have he : MapsTo.restrict (id : X → X) s s (mapsTo_id s) = (Homeomorph.refl s : s → s) := by
    funext x
    rfl
  rw [he, isCoveringMap_iff_isCoveringMapOn_univ]
  exact (Homeomorph.refl s).isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
    (fun x _ => (Set.finite_singleton x).subset (by intro y hy; exact hy))
    (Homeomorph.refl s).isLocalHomeomorph.isLocalHomeomorphOn

/-- **Homotopic on `X ∖ A` ⇒ isotopic relative to `A`.** -/
theorem isotopicToIdRel_of_homotopic {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] {A : Set X} (hA : A.Finite)
    {π : ℂ → X} (hπ : IsHoloDiscCover A π)
    (hcomp : ∀ p ∈ frontier Aᶜ, ∃ (B : Set X) (πp : ℂ → X), p ∉ B ∧ Disjoint Aᶜ B ∧
      IsHoloDiscCover B πp)
    {K : ℝ} {h : X ≃ₜ X} (hK : IsKQuasiconformal K h) (hsA : ∀ x, x ∉ A → h.symm x ∉ A)
    {H : C(I × (Aᶜ : Set X), (Aᶜ : Set X))} (hH0 : ∀ x, H (0, x) = x)
    (hH1 : ∀ x, (H (1, x) : X) = h x) :
    IsotopicToIdRel A h := by
  have hlift := hasDeckLift_of_homotopic hπ hsA hH0 hH1
  have hU : IsOpen Aᶜ := hA.isClosed.isOpen_compl
  obtain ⟨Φ, hid, -, hcomm, -, -⟩ := exists_qc_ambientIsotopy_of_hasDeckLift hA hπ hK hlift
    hU (g := id) (mapsTo_id _) (isCoveringMap_restrict_id _)
    (fun u _ => mdifferentiableAt_id) (fun u _ => ⟨id, mdifferentiableAt_id,
      Eventually.of_forall fun _ => rfl⟩) hcomp
  refine ⟨Φ, fun t a ha => hid t a (not_not.2 ha), fun x => ?_⟩
  have hfin : ∀ y, Φ.finalHomeomorph y = Φ.final y := fun y => Φ.finalHomeomorph_apply y
  have heq : (Φ.finalHomeomorph : X → X) = h :=
    Continuous.ext_on (dense_compl_of_finite hA) Φ.finalHomeomorph.continuous h.continuous
      fun u hu => hcomm u hu
  rw [← hfin, heq]

/-- Every point of a finite set `A` in a Hausdorff space has a punctured neighbourhood in `Aᶜ`. -/
theorem eventually_compl_of_finite {X : Type*} [TopologicalSpace X] [T2Space X] {A : Set X}
    (hA : A.Finite) (p : X) : ∀ᶠ y in 𝓝[≠] p, y ∈ Aᶜ := by
  have hO : (A \ {p})ᶜ ∈ 𝓝 p :=
    (hA.diff).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hO] with y hy hyp hyA
  exact hy ⟨hyA, hyp⟩

/-- **Homotopic on `X ∖ A` ⇒ isotopic relative to `A`**, with no comparison surfaces: only a
disc cover of `X ∖ A` is needed. -/
theorem isotopicToIdRel_of_homotopic' {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] {A : Set X} (hA : A.Finite)
    {π : ℂ → X} (hπ : IsHoloDiscCover A π)
    {K : ℝ} {h : X ≃ₜ X} (hK : IsKQuasiconformal K h) (hsA : ∀ x, x ∉ A → h.symm x ∉ A)
    {H : C(I × (Aᶜ : Set X), (Aᶜ : Set X))} (hH0 : ∀ x, H (0, x) = x)
    (hH1 : ∀ x, (H (1, x) : X) = h x) :
    IsotopicToIdRel A h := by
  have hlift := hasDeckLift_of_homotopic hπ hsA hH0 hH1
  have hU : IsOpen Aᶜ := hA.isClosed.isOpen_compl
  obtain ⟨Φ, hid, -, hcomm, -, -⟩ := exists_qc_ambientIsotopy_of_hasDeckLift_punctured hA hπ hK
    hlift hU (g := id) (mapsTo_id _) (isCoveringMap_restrict_id _)
    (fun u _ => mdifferentiableAt_id) (fun u _ => ⟨id, mdifferentiableAt_id,
      Eventually.of_forall fun _ => rfl⟩) (fun p _ => eventually_compl_of_finite hA p)
  refine ⟨Φ, fun t a ha => hid t a (not_not.2 ha), fun x => ?_⟩
  have hfin : ∀ y, Φ.finalHomeomorph y = Φ.final y := fun y => Φ.finalHomeomorph_apply y
  have heq : (Φ.finalHomeomorph : X → X) = h :=
    Continuous.ext_on (dense_compl_of_finite hA) Φ.finalHomeomorph.continuous h.continuous
      fun u hu => hcomm u hu
  rw [← hfin, heq]

end Thurston.MS
