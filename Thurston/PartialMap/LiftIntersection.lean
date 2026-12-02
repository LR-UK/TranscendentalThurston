module

public import Thurston.Foliation.Basic
public import Thurston.PartialMap.EmbeddedLiftHomotopy
public import Mathlib.Data.ENat.Lattice

@[expose] public section

/-! # Zero intersection is inherited by closed lifts -/

open Set Function

namespace Thurston

variable {X : Type*} [TopologicalSpace X]

/-- Zero geometric intersection is witnessed by disjoint representatives. The
representatives in this statement are maps of the circle. -/
theorem loopInt_eq_zero_iff_exists_disjoint {α β : C(Circle, X)} :
    loopInt α β = 0 ↔
      ∃ a b : C(Circle, X), a.Homotopic α ∧ b.Homotopic β ∧ Disjoint (range a) (range b) := by
  have hdisj (a b : C(Circle, X)) :
      {p : Circle × Circle | a p.1 = b p.2} = ∅ ↔ Disjoint (range a) (range b) := by
    rw [disjoint_left]
    constructor
    · rintro h _ ⟨u, rfl⟩ ⟨v, hv⟩
      have hm : (u, v) ∈ {p : Circle × Circle | a p.1 = b p.2} := hv.symm
      rw [h] at hm
      exact hm
    · intro h
      exact eq_empty_iff_forall_notMem.2 fun ⟨u, v⟩ he =>
        h (mem_range_self u) ⟨v, he.symm⟩
  have hinf : loopInt α β = 0 ↔
      ∃ a ∈ loopClass α, ∃ b ∈ loopClass β, Disjoint (range a) (range b) := by
    simp only [loopInt, ENat.iInf_eq_zero, exists_prop, encard_eq_zero, hdisj]
  refine hinf.trans ⟨?_, ?_⟩
  · rintro ⟨a, ha, b, hb, h⟩
    have oriented {a b : C(Circle, X)} (h : UnorientedHomotopic a b) :
        ∃ c : C(Circle, X), c.Homotopic b ∧ range c = range a := by
      rcases h with h | h
      · exact ⟨a, h, rfl⟩
      · refine ⟨reverseLoop a, ?_, ?_⟩
        · simpa only [reverseLoop_reverseLoop] using homotopic_reverseLoop h
        · change range (a ∘ Inv.inv) = range a
          rw [range_comp, inv_surjective.range_eq, image_univ]
    obtain ⟨a', ha', ha'r⟩ := oriented (show UnorientedHomotopic a α from ha)
    obtain ⟨b', hb', hb'r⟩ := oriented (show UnorientedHomotopic b β from hb)
    exact ⟨a', b', ha', hb', ha'r.symm ▸ hb'r.symm ▸ h⟩
  · rintro ⟨a, b, ha, hb, h⟩
    exact ⟨a, Or.inl ha, b, Or.inl hb, h⟩

/-- Lifts of two classes of zero intersection have zero intersection in the ambient
surface containing the covering domain. The parametrisations can wind around the
target loops different numbers of times. -/
theorem loopInt_eq_zero_of_lifts {E Z : Type*} [TopologicalSpace E] [TopologicalSpace Z]
    {p : E → X} (hp : IsCoveringMap p) (i : C(E, Z)) (hi : Injective i)
    {α β : C(Circle, X)} {a b : C(Circle, E)} (r s : C(Circle, Circle))
    (ha : p ∘ a = α ∘ r) (hb : p ∘ b = β ∘ s) (h : loopInt α β = 0) :
    loopInt (i.comp a) (i.comp b) = 0 := by
  obtain ⟨α', β', hα, hβ, hdisj⟩ := loopInt_eq_zero_iff_exists_disjoint.1 h
  obtain ⟨H⟩ := hα.symm
  obtain ⟨K⟩ := hβ.symm
  obtain ⟨a', F, -, hpa⟩ := hp.exists_homotopic_lift_comp H r ha
  obtain ⟨b', G, -, hpb⟩ := hp.exists_homotopic_lift_comp K s hb
  apply loopInt_eq_zero_iff_exists_disjoint.2
  refine ⟨i.comp a', i.comp b', (ContinuousMap.Homotopic.refl i).comp (show a'.Homotopic a from ⟨F.symm⟩),
    (ContinuousMap.Homotopic.refl i).comp (show b'.Homotopic b from ⟨G.symm⟩), disjoint_left.2 ?_⟩
  rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
  have he : b' v = a' u := hi (show i (b' v) = i (a' u) from hv)
  exact (disjoint_left.1 hdisj) (mem_range_self (r u))
    ⟨s v, (congrFun hpb v).symm.trans ((congrArg p he).trans (congrFun hpa u))⟩

end Thurston

