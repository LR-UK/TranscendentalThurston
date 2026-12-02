module

public import Thurston.PartialMap.DescendantIntersection
public import Thurston.PartialMap.MarkedLiftTransport

@[expose] public section

/-! # Closed lifts of an intermediate loop through the shorter iterate -/

open Set Function SurfaceDynamics

noncomputable section

namespace Thurston

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  {f : LocalMap S} {A : Set S}
  (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A) (m n : ℕ)
  {β : C(Circle, f.regularIterateDomain A n)}

local notation "D" n => f.regularIterateDomain A n
local notation "p" n => f.regularIterateMap A n
local notation "pstep" => f.regularIterateStep A m n
local notation "ι" n => regularDomainInclusion hA n

/-- The regular longer domain is a subdomain of the shorter one. -/
def regularShortInclusion : C(D (m + n), D m) :=
  ⟨inclusion (f.regularIterateDomain_add_subset hA m n), continuous_inclusion _⟩

/-- A lift in the split covering gives a lift through the full shorter iterate. -/
def ClosedCircleLift.includeRegularStep (L : ClosedCircleLift pstep β) :
    ClosedCircleLift (p m) ((ι n).comp β) where
  loop := (regularShortInclusion hA m n).comp L.loop
  simple := (inclusion_injective (f.regularIterateDomain_add_subset hA m n)).comp L.simple
  degree := L.degree
  degree_pos := L.degree_pos
  projection z := by
    have h := congrFun (f.regularIterateStep_comp_inclusion hA m n) (L.loop z)
    exact h.symm.trans (congrArg (ι n) (L.projection z))

/-- A lift of a loop contained in the intermediate regular domain already lies
in the regular domain of the longer iterate. -/
def ClosedCircleLift.restrictRegularStep (L : ClosedCircleLift (p m) ((ι n).comp β)) :
    ClosedCircleLift pstep β := by
  let T (z : Circle) : D (m + n) := by
    let x := L.loop z
    have he : f.totalize^[m] (x : S) = (β (circlePower (L.degree : ℤ) z) : S) :=
      congrArg Subtype.val (L.projection z)
    have hT : f.totalize^[m] (x : S) ∈ D n := he.symm ▸ (β _).2
    exact ⟨x, f.mem_iterateDomain_add.2 ⟨x.2.1, hT.1⟩, by
      rw [f.totalize_iterate_add]
      exact hT.2⟩
  refine ⟨⟨T, (continuous_subtype_val.comp L.loop.continuous).subtype_mk _⟩,
    ?_, L.degree, L.degree_pos, ?_⟩
  · intro x y h
    exact L.simple (Subtype.ext (congrArg (fun y : D (m + n) => (y : S)) h))
  · intro z
    apply Subtype.ext
    exact congrArg (fun y : (Aᶜ : Set S) => (y : S)) (L.projection z)

namespace ClosedCircleLiftImage

/-- Closed-lift images in the split covering are in bijection with the images in
the shorter iterate, provided the target loop is in the intermediate domain. -/
def equivOfRegularStep :
    ClosedCircleLiftImage pstep β ≃ ClosedCircleLiftImage (p m) ((ι n).comp β) :=
  Equiv.ofBijective
    (fun C => ⟨regularShortInclusion hA m n '' C.1, C.choose.includeRegularStep hA m n, by
      change range (regularShortInclusion hA m n ∘ C.choose.loop) = _
      rw [range_comp, C.range_choose]⟩)
    (by
      constructor
      · intro C C' he
        apply Subtype.ext
        have h : regularShortInclusion hA m n '' C.1 = regularShortInclusion hA m n '' C'.1 :=
          congrArg (fun T : ClosedCircleLiftImage (p m) ((ι n).comp β) => T.1) he
        exact (inclusion_injective (f.regularIterateDomain_add_subset hA m n)).image_injective h
      · intro C
        let L := C.choose.restrictRegularStep hA m n
        refine ⟨⟨range L.loop, L, rfl⟩, Subtype.ext ?_⟩
        change regularShortInclusion hA m n '' range L.loop = C.1
        rw [← range_comp]
        exact C.range_choose)

/-- The shorter-iterate correspondence preserves degree and marked class. -/
theorem degree_homotopic_equivOfRegularStep (cov : IsCoveringMap (p m)) (hβ : Injective β)
    (C : ClosedCircleLiftImage pstep β) :
    ((equivOfRegularStep hA m n C).choose.degree = C.choose.degree) ∧
      ((ι (m + n)).comp C.choose.loop).Homotopic ((ι m).comp
        (equivOfRegularStep hA m n C).choose.loop) := by
  let K := equivOfRegularStep hA m n C
  have hR : range K.choose.loop = range (C.choose.includeRegularStep hA m n).loop := by
    rw [K.range_choose]
    change regularShortInclusion hA m n '' C.1 = range (regularShortInclusion hA m n ∘ C.choose.loop)
    rw [range_comp, C.range_choose]
  have hβ' : Injective ((ι n).comp β) :=
    (inclusion_injective (f.regularIterateDomain_subset_compl hA n)).comp hβ
  refine ⟨ClosedCircleLift.degree_eq_of_range_eq cov hβ' hR, ?_⟩
  have hh := ClosedCircleLift.homotopic_of_range_eq cov hβ' hR
  exact (ContinuousMap.Homotopic.refl (ι m)).comp hh

end ClosedCircleLiftImage

end Thurston
