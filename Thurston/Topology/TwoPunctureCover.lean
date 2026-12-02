module

public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Topology.Homotopy.Lifting
public import TauCeti.AlgebraicTopology.UniversalCover.Classification.Cyclic

@[expose] public section

/-! # The covering classification used on a two-marked sphere -/

open Function Set Topology

namespace Thurston

abbrev PuncturedComplex := {z : ℂ // z ≠ 0}

namespace PuncturedComplex

def one : PuncturedComplex := ⟨1, one_ne_zero⟩

/-- The punctured-plane fundamental group at one is cyclic, via the
exponential cover and its integer deck translations. -/
theorem isCyclic_fundamentalGroup : IsCyclic (FundamentalGroup PuncturedComplex one) := by
  let s : ℂ := 2 * Real.pi * Complex.I
  let H := AddSubgroup.zmultiples s
  let _ : IsAddCyclic H := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq H).2 ⟨s, rfl⟩
  have hz : (⟨Complex.exp 0, Complex.exp_ne_zero 0⟩ : PuncturedComplex) = one :=
    Subtype.ext Complex.exp_zero
  let e := Complex.isAddQuotientCoveringMap_exp.fundamentalGroupEquiv ⟨0, hz⟩
  exact (e.trans MulOpposite.opMulEquiv.symm).isCyclic.mpr inferInstance

/-- The sign records whether the two ends are preserved or interchanged. -/
noncomputable def signedPower (swap : Bool) (d : ℕ) (z : PuncturedComplex) : PuncturedComplex :=
  ⟨(z : ℂ) ^ (if swap then -(d : ℤ) else d), zpow_ne_zero _ z.2⟩

theorem isCoveringMap_signedPower (swap : Bool) {d : ℕ} (hd : 0 < d) :
    IsCoveringMap (signedPower swap d) := by
  unfold signedPower
  refine isCoveringMap_zpow _ ?_
  cases swap <;> simpa using (Nat.cast_ne_zero.mpr hd.ne' : (d : ℂ) ≠ 0)

theorem signedPower_one (swap : Bool) (d : ℕ) : signedPower swap d one = one := by
  apply Subtype.ext
  simp [signedPower, one]

/-- The signed power has exactly `d` points above one. -/
theorem card_fiber_signedPower (swap : Bool) {d : ℕ} (hd : 0 < d) :
    Nat.card ((signedPower swap d) ⁻¹' {one}) = d := by
  let _ : NeZero d := ⟨hd.ne'⟩
  have hpow (z : PuncturedComplex) :
      z ∈ ((signedPower swap d) ⁻¹' {one}) ↔ (z : ℂ) ^ d = 1 := by
    cases swap <;>
      simp [mem_preimage, signedPower, one, Subtype.ext_iff, zpow_neg]
  let e : ((signedPower swap d) ⁻¹' {one} : Set PuncturedComplex) ≃ rootsOfUnity d ℂ :=
    { toFun := fun z => ⟨Units.mk0 z.1.1 z.1.2, (mem_rootsOfUnity' _ _).2 ((hpow z.1).1 z.2)⟩
      invFun := fun ζ => ⟨⟨(ζ.1 : ℂ), ζ.1.ne_zero⟩, (hpow _).2 ((mem_rootsOfUnity' _ _).1 ζ.2)⟩
      left_inv := fun _ => rfl
      right_inv := fun ζ => Subtype.ext (Units.ext (by rfl)) }
  exact (Nat.card_congr e).trans (Complex.card_rootsOfUnity d)

/-- A punctured-plane covering of degree `d` admits the power-map
coordinate for either choice of end permutation. -/
theorem exists_homeomorph_comp_signedPower_eq
    {p : PuncturedComplex → PuncturedComplex} (hp : IsCoveringMap p)
    {d : ℕ} (hd : 0 < d) (x : p ⁻¹' {one}) (hcard : Nat.card (p ⁻¹' {one}) = d) (swap : Bool) :
    ∃ e : PuncturedComplex ≃ₜ PuncturedComplex, e x = one ∧ signedPower swap d ∘ e = p := by
  let _ := isCyclic_fundamentalGroup
  have he : Surjective (fun z : ℂ => (⟨z.exp, z.exp_ne_zero⟩ : PuncturedComplex)) :=
    fun z => ⟨Complex.log z, Subtype.ext (Complex.exp_log z.2)⟩
  let _ : PathConnectedSpace PuncturedComplex :=
    he.pathConnectedSpace Complex.isCoveringMap_exp.continuous
  let _ : LocallyPathConnectedSpace PuncturedComplex :=
    (isOpen_ne : IsOpen {z : ℂ | z ≠ 0}).locallyPathConnectedSpace
  exact hp.exists_homeomorph_comp_eq_of_card_fiber_eq (isCoveringMap_signedPower swap hd)
    x ⟨one, signedPower_one swap d⟩ (hcard.trans (card_fiber_signedPower swap hd).symm)

end PuncturedComplex
end Thurston
