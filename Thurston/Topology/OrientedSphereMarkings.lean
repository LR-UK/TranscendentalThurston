module

public import Thurston.Teichmuller.QCCalculus
public import Mathlib.Topology.Compactification.OnePoint.Basic

@[expose] public section

/-! # Orientation of sphere markings under relative changes of coordinates -/

open Set Topology

namespace Thurston

local notation "Sphere" => OnePoint ℂ

/-- The orientation-preserving sphere homeomorphisms are precisely those
homotopic to the identity, the degree-one condition. -/
def PositiveSphereHomeomorph (h : Sphere ≃ₜ Sphere) : Prop :=
  (h : C(Sphere, Sphere)).Homotopic (ContinuousMap.id Sphere)

theorem PositiveSphereHomeomorph.symm {h : Sphere ≃ₜ Sphere}
    (hh : PositiveSphereHomeomorph h) : PositiveSphereHomeomorph h.symm := by
  have H := ContinuousMap.Homotopic.comp
    (ContinuousMap.Homotopic.refl (h.symm : C(Sphere, Sphere))) hh
  have e : (h.symm : C(Sphere, Sphere)).comp (h : C(Sphere, Sphere)) = ContinuousMap.id Sphere :=
    ContinuousMap.ext fun x => h.symm_apply_apply x
  rw [e, ContinuousMap.comp_id] at H
  exact H.symm

theorem PositiveSphereHomeomorph.trans {f g : Sphere ≃ₜ Sphere}
    (hf : PositiveSphereHomeomorph f) (hg : PositiveSphereHomeomorph g) :
    PositiveSphereHomeomorph (f.trans g) := by
  have H := ContinuousMap.Homotopic.comp hg hf
  rw [ContinuousMap.comp_id] at H
  exact H

/-- Relative isotopy implies the same orientation as the identity. -/
theorem positiveSphereHomeomorph_of_isotopicToIdRel
    {A : Set Sphere} {h : Sphere ≃ₜ Sphere} (hi : IsotopicToIdRel A h) :
    PositiveSphereHomeomorph h := by
  obtain ⟨Φ, -, hΦ⟩ := hi
  have H : (ContinuousMap.id Sphere).Homotopic (h : C(Sphere, Sphere)) :=
    ⟨{ toContinuousMap := Φ.toContinuousMap
       map_zero_left := Φ.map_zero_left
       map_one_left := fun x => (Φ.final_apply x).symm.trans (hΦ x) }⟩
  exact H.symm

/-- Replacing a marking within its isotopy class preserves its orientation. -/
theorem positiveSphereHomeomorph_of_relative_replacement
    {A : Set Sphere} {f g : Sphere ≃ₜ Sphere}
    (hg : PositiveSphereHomeomorph g) (h : IsotopicToIdRel A (f.trans g.symm)) :
    PositiveSphereHomeomorph f := by
  have hPos := (positiveSphereHomeomorph_of_isotopicToIdRel h).trans hg
  have he : (f.trans g.symm).trans g = f :=
    Homeomorph.ext fun x => g.apply_symm_apply (f x)
  rwa [he] at hPos

end Thurston
