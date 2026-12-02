module

public import Thurston.Topology.EntireJordanLifts
public import Thurston.Topology.JordanLoopLabels
public import Thurston.Topology.PeripheralDisc
public import Thurston.Obstruction.AnnularLiftBound
public import Thurston.Obstruction.GeometricMatrix

@[expose] public section

/-! # The bounded marked labels of actual geometric lifts of an entire map -/

open Set Function Metric LiZhongQC SurfaceDynamics TauCeti
open scoped Classical

noncomputable section

namespace Thurston

/-- For an entire map in common source and target plane coordinates,
bounded sides give finite nonempty marked label sets. A closed pullback
maps its labels into the target labels, and distinct lifts of the same
curve have disjoint label sets. -/
theorem exists_boundedLabels_of_entire_map
    {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
    {f : LocalMap S} {A : Finset S} {e : S}
    (he : e ∈ A) (hsource : (f.source : Set S) = {e}ᶜ)
    (J : f.source ≃ₜ ℂ) (hf : Continuous f.map) (ho : IsOpenMap f.map)
    (hinto : ∀ x : f.source, f.map x ∈ f.source)
    (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    (hcov : IsCoveringMap (f.regularIterateMap (A : Set S) 1))
    {ι : Type*} (c : ι → CurveRep A)
    (hc : Injective (fun i => (Quotient.mk _ (c i) : SimpleClass A))) :
    ∃ B : ι → Set S, (∀ i, (B i).Finite) ∧ (∀ i, (B i).Nonempty) ∧
      (∀ i j, GeometricLiftsInClass hA 1 (c i) (c j) → MapsTo f.totalize (B i) (B j)) ∧
      (∀ j (a b : Σ i, GeometricLiftsInClass hA 1 (c i) (c j)),
        a ≠ b → Disjoint (B a.1) (B b.1)) := by
  let H : f.source → f.source := fun x => ⟨f.map x, hinto x⟩
  let F : ℂ → ℂ := J ∘ H ∘ J.symm
  have hFc : Continuous F :=
    J.continuous.comp ((hf.subtype_mk hinto).comp J.symm.continuous)
  have hFo : IsOpenMap F := J.isOpenMap.comp ((ho.codRestrict hinto).comp J.symm.isOpenMap)
  have hin (x : puncturedOpens A) : (x : S) ∈ f.source := by
    change (x : S) ∈ (f.source : Set S)
    rw [hsource]
    exact fun h => x.2 ((mem_singleton_iff.1 h).symm ▸ he)
  let u : C(puncturedOpens A, ℂ) :=
    ⟨fun x => J ⟨x, hin x⟩, J.continuous.comp (continuous_subtype_val.subtype_mk hin)⟩
  have hui : Injective u := by
    intro x y h
    exact Subtype.ext (congrArg (fun z : f.source => (z : S)) (J.injective h))
  let C (i : ι) := u.comp (c i).loop
  let D (i : ι) := filledHull (range (C i))
  let B (i : ι) := {x : S | ∃ hx : x ∈ f.source, x ∈ A ∧ J ⟨x, hx⟩ ∈ D i}
  let L (i j : ι) := GeometricLiftsInClass hA 1 (c i) (c j)
  let I := regularDomainInclusion hA 1
  have hI : Injective I := inclusion_injective (f.regularIterateDomain_subset_compl hA 1)
  let P {i j : ι} (a : L i j) := I.comp a.1.choose.loop
  have hP {i j : ι} (a : L i j) : Injective (P a) := hI.comp a.1.choose.simple
  have hC (i : ι) : IsJordanCurve (range (C i)) :=
    isJordanCurve_range (C i).continuous (hui.comp (c i).simple)
  have hCJ {i j : ι} (a : L i j) : IsJordanCurve (range (u.comp (P a))) :=
    isJordanCurve_range (u.comp (P a)).continuous (hui.comp (hP a))
  have hside (x : f.source) (hx : (x : S) ∈ A) (γ δ : C(Circle, puncturedOpens A))
      (hγ : Injective γ) (hδ : Injective δ) (hh : UnorientedHomotopic γ δ) :
      J x ∈ filledHull (range (u.comp γ)) ↔ J x ∈ filledHull (range (u.comp δ)) := by
    let Q : C(puncturedOpens A, {z : ℂ // z ≠ J x}) :=
      ⟨fun y => ⟨u y, fun h => y.2 ((congrArg (fun z : f.source => (z : S)) (J.injective h)).symm ▸ hx)⟩,
        u.continuous.subtype_mk _⟩
    have hQ : Injective Q := fun _ _ h => hui (congrArg Subtype.val h)
    rcases hh with hh | hh
    · exact mem_filledHull_iff_of_homotopic_punctured ((ContinuousMap.Homotopic.refl Q).comp hh)
        (hQ.comp hγ) (hQ.comp hδ)
    · have h := mem_filledHull_iff_of_homotopic_punctured
        ((ContinuousMap.Homotopic.refl Q).comp hh) (hQ.comp hγ) (hQ.comp (hδ.comp inv_injective))
      have hr : range (u.comp (reverseLoop δ)) = range (u.comp δ) := by
        change range ((u ∘ δ) ∘ Inv.inv) = range (u.comp δ)
        rw [range_comp (u ∘ δ) Inv.inv, inv_surjective.range_eq, image_univ]
        rfl
      change J x ∈ filledHull (range (u.comp γ)) ↔
        J x ∈ filledHull (range (u.comp (reverseLoop δ))) at h
      rwa [hr] at h
  have hm {i j : ι} (a : L i j) :
      MapsTo F (range (u.comp (P a))) (range (C j)) := by
    rintro _ ⟨t, rfl⟩
    refine ⟨circlePower (a.1.choose.degree : ℤ) t, ?_⟩
    have hp := congrArg Subtype.val (a.1.choose.projection t)
    let x := a.1.choose.loop t
    have hx' : (x : S) ∈ f.iterateDomain 1 := x.2.1
    have hx : (x : S) ∈ f.source := by rwa [f.iterateDomain_one] at hx'
    change f.totalize^[1] (x : S) = ((c j).loop (circlePower (a.1.choose.degree : ℤ) t) : S) at hp
    rw [Function.iterate_one, f.totalize_eq hx] at hp
    change J ⟨_, _⟩ = J (H (J.symm (J ⟨(x : S), hx⟩)))
    rw [J.symm_apply_apply]
    exact congrArg J (Subtype.ext hp.symm)
  have hBn (i : ι) : (B i).Nonempty := by
    by_contra hn
    obtain ⟨E, hEs, -, hEd⟩ := (hC i).exists_homeomorph_image_sphere
    let Φ : ℂ → S := fun z => J.symm (E z)
    let d := (⟨E.symm, E.symm.continuous⟩ : C(ℂ, ℂ)).comp (C i)
    have hd (t : Circle) : d t ∈ sphere (0 : ℂ) 1 := by
      have ht : C i t ∈ E '' sphere (0 : ℂ) 1 := hEs.symm ▸ mem_range_self t
      obtain ⟨z, hz, heq⟩ := ht
      change E.symm (C i t) ∈ sphere (0 : ℂ) 1
      rw [← heq, E.symm_apply_apply]
      exact hz
    have hΦ (t : Circle) : Φ (d t) = ((c i).loop t : S) := by
      change (J.symm (E (E.symm (C i t))) : S) = _
      rw [E.apply_symm_apply]
      exact congrArg (fun z : f.source => (z : S)) (J.symm_apply_apply ⟨(c i).loop t, hin ((c i).loop t)⟩)
    have hΦA : MapsTo Φ (closedBall 0 1) ((A : Set S)ᶜ) := by
      intro z hz hzA
      apply hn
      refine ⟨Φ z, (J.symm (E z)).2, hzA, ?_⟩
      change J (J.symm (E z)) ∈ D i
      rw [J.apply_symm_apply]
      change E z ∈ filledHull (range (C i))
      rw [← hEd]
      exact mem_image_of_mem E hz
    exact not_essential_of_disc (c i).loop
      (continuous_subtype_val.comp (J.symm.continuous.comp E.continuous))
      hΦA d hd hΦ (c i).essential
  refine ⟨B, fun i => A.finite_toSet.subset (fun _ h => h.choose_spec.1), hBn, ?_, ?_⟩
  · intro i j a x hx
    obtain ⟨hx, hxA, hxD⟩ := hx
    let p : f.source := ⟨x, hx⟩
    have hpa : J p ∈ filledHull (range (u.comp (P a))) :=
      (hside p hxA (P a) (c i).loop (hP a) (c i).simple a.2).2 hxD
    have hpnot : J p ∉ range (u.comp (P a)) := by
      rintro ⟨t, ht⟩
      exact (P a t).2 ((congrArg (fun z : f.source => (z : S)) (J.injective ht)).symm ▸ hxA)
    have hpf := (mapsTo_jordan_inside_of_entire_map hFc hFo (hCJ a) (hC j) (hm a)
      ⟨hpa, hpnot⟩).1
    rw [f.totalize_eq hx]
    refine ⟨hinto p, hA p hxA, ?_⟩
    change J (H p) ∈ D j
    change J (H (J.symm (J p))) ∈ D j at hpf
    rwa [J.symm_apply_apply] at hpf
  · intro j a b hab
    have hne : a.2.1 ≠ b.2.1 := by
      intro h
      have hCeq : range a.2.1.choose.loop = range b.2.1.choose.loop := congrArg
        (fun W => range W.choose.loop) h
      have hhom := ClosedCircleLift.homotopic_of_range_eq hcov (c j).simple hCeq
      have hbetween : UnorientedHomotopic (P a.2) (P b.2) :=
        Or.inl ((ContinuousMap.Homotopic.refl I).comp hhom.symm)
      have hi : a.1 = b.1 := hc (Quotient.sound (a.2.2.symm.trans (hbetween.trans b.2.2)))
      apply hab
      cases a with
      | mk a Lₐ =>
        cases b with
        | mk b Lᵦ =>
          cases hi
          have hEq : Lₐ = Lᵦ := Subtype.ext h
          rw [hEq]
    have hsep := ClosedCircleLiftImage.pairwiseDisjoint_range hcov (c j).simple hne
    have hu : Disjoint (range (u.comp (P a.2))) (range (u.comp (P b.2))) := by
      apply disjoint_left.2
      rintro _ ⟨t, rfl⟩ ⟨s, hs⟩
      have hp := hI (hui hs)
      exact disjoint_left.1 hsep (mem_range_self t) ⟨s, hp⟩
    have hD := disjoint_filledHull_of_entire_lifts hFc hFo (hCJ a.2) (hCJ b.2) (hC j)
      (hm a.2) (hm b.2) hu
    apply disjoint_left.2
    rintro x ⟨hx, hxA, hxa⟩ ⟨_, _, hxb⟩
    let p : f.source := ⟨x, hx⟩
    exact disjoint_left.1 hD
      ((hside p hxA (P a.2) (c a.1).loop (hP a.2) (c a.1).simple a.2.2).2 hxa)
      ((hside p hxA (P b.2) (c b.1).loop (hP b.2) (c b.1).simple b.2.2).2 hxb)

end Thurston
