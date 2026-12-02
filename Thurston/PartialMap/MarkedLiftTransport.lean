module

public import Thurston.PartialMap.ClosedLiftImageFactor

@[expose] public section

/-! # Independence of the class and degree under lift parametrisations -/

open Set Function Topology

noncomputable section

namespace Thurston

namespace ClosedCircleLift

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
  {p : E → X} {β : C(Circle, X)}

/-- Equal lift images have freely homotopic parametrisations. -/
theorem homotopic_of_range_eq (cov : IsCoveringMap p) (hβ : Injective β)
    {L M : ClosedCircleLift p β} (h : range L.loop = range M.loop) :
    M.loop.Homotopic L.loop := by
  obtain ⟨z, -, hz⟩ := exists_rotation_of_range_eq cov hβ h
  let P := PathConnectedSpace.somePath (1 : Circle) z
  refine ⟨{ toFun := fun p => M.loop (P p.1 * p.2)
            continuous_toFun := M.loop.continuous.comp ((P.continuous.comp continuous_fst).mul continuous_snd)
            map_zero_left := fun w => by simp [P.source]
            map_one_left := fun w => by simpa only [P.target] using hz w }⟩

end ClosedCircleLift

namespace ClosedCircleLiftImage

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
  {p : E → X} {β γ : C(Circle, X)}

/-- Transport of a closed lift image preserves its degree and its upstairs free homotopy class. -/
theorem degree_homotopic_transport (cov : IsCoveringMap p) (H : β.Homotopy γ)
    (hγ : Injective γ) (C : ClosedCircleLiftImage p β) :
    (C.transport cov H hγ).choose.degree = C.choose.degree ∧
      C.choose.loop.Homotopic (C.transport cov H hγ).choose.loop := by
  let L := C.choose
  let M := (L.exists_transport cov H hγ).choose
  let E := C.transport cov H hγ
  obtain ⟨F, hdeg, -⟩ := (L.exists_transport cov H hγ).choose_spec
  have hR : range E.choose.loop = range M.loop := E.range_choose
  exact ⟨(ClosedCircleLift.degree_eq_of_range_eq cov hγ hR).trans hdeg,
    (show L.loop.Homotopic M.loop from ⟨F⟩).trans
      (ClosedCircleLift.homotopic_of_range_eq cov hγ hR)⟩

/-- Reversal gives a bijection of the distinct lift images, retaining each underlying set. -/
def equivOfReverse : ClosedCircleLiftImage p β ≃ ClosedCircleLiftImage p (reverseLoop β) :=
  Equiv.ofBijective
    (fun C => ⟨C.1, C.choose.reverse, C.choose.range_reverse.trans C.range_choose⟩) (by
      constructor
      · intro C D h
        exact Subtype.ext (congrArg (fun D : ClosedCircleLiftImage p (reverseLoop β) => D.1) h)
      · intro C
        let H := C.choose.reverse
        let L : ClosedCircleLift p β := (reverseLoop_reverseLoop β) ▸ H
        have hL : range L.loop = C.1 := by
          have h : ∀ {b c : C(Circle, X)} (e : b = c) (K : ClosedCircleLift p b),
              range ((e ▸ K : ClosedCircleLift p c).loop) = range K.loop := by
            intro b c e K
            subst c
            rfl
          exact (h (reverseLoop_reverseLoop β) H).trans
            (C.choose.range_reverse.trans C.range_choose)
        exact ⟨⟨C.1, L, hL⟩, Subtype.ext rfl⟩)

/-- Reversing the target retains the degree and reverses the lifted parametrisation. -/
theorem degree_homotopic_equivOfReverse (cov : IsCoveringMap p) (hβ : Injective β)
    (L : ClosedCircleLiftImage p β) :
    (equivOfReverse L).choose.degree = L.choose.degree ∧
      UnorientedHomotopic L.choose.loop (equivOfReverse L).choose.loop := by
  let E := equivOfReverse L
  have hs : Injective (reverseLoop β) := hβ.comp inv_injective
  have hR : range E.choose.loop = range L.choose.reverse.loop :=
    E.range_choose.trans ((L.choose.range_reverse.trans L.range_choose).symm)
  have hdegree := ClosedCircleLift.degree_eq_of_range_eq cov hs hR
  have hclass := ClosedCircleLift.homotopic_of_range_eq cov hs hR
  refine ⟨hdegree, Or.inr ?_⟩
  have h : (reverseLoop L.choose.loop).Homotopic E.choose.loop := hclass
  simpa only [reverseLoop_reverseLoop] using homotopic_reverseLoop h

/-- An unoriented free homotopy of simple target loops bijects the lift images
while preserving degree and the unoriented class of every upstairs lift. -/
theorem exists_equiv_of_unorientedHomotopic (cov : IsCoveringMap p)
    (hβ : Injective β) (hγ : Injective γ) (h : UnorientedHomotopic β γ) :
    ∃ e : ClosedCircleLiftImage p β ≃ ClosedCircleLiftImage p γ,
      ∀ L, (e L).choose.degree = L.choose.degree ∧
        UnorientedHomotopic L.choose.loop (e L).choose.loop := by
  rcases h with hh | hh
  · obtain ⟨H⟩ := hh
    refine ⟨equivOfHomotopy cov H hβ hγ, fun L => ?_⟩
    have h := degree_homotopic_transport cov H hγ L
    exact ⟨h.1, Or.inl h.2⟩
  · obtain ⟨H⟩ := hh
    have hr : Injective (reverseLoop γ) := hγ.comp inv_injective
    let E := equivOfHomotopy cov H hβ hr
    let R : ClosedCircleLiftImage p γ ≃ ClosedCircleLiftImage p (reverseLoop γ) := equivOfReverse
    refine ⟨E.trans R.symm, fun L => ?_⟩
    have hf := degree_homotopic_transport cov H hr L
    have hr' := degree_homotopic_equivOfReverse cov hγ (R.symm (E L))
    change (R (R.symm (E L))).choose.degree = (R.symm (E L)).choose.degree ∧
      UnorientedHomotopic (R.symm (E L)).choose.loop (R (R.symm (E L))).choose.loop at hr'
    rw [R.apply_symm_apply] at hr'
    exact ⟨hr'.1.symm.trans hf.1, UnorientedHomotopic.trans (Or.inl hf.2)
      (UnorientedHomotopic.symm hr'.2)⟩

end ClosedCircleLiftImage

end Thurston

