module

public import Thurston.Levy.ConformalCoreClassUniqueness
public import Thurston.Levy.PeripheralCylinderGaussBonnet
public import Thurston.Levy.LongCylinderPacking
public import Thurston.PartialMap.LiftIntersection

@[expose] public section

/-! # The finite family of long cylinders on a marked surface -/

open Set Function Topology LiZhongQC
open scoped Manifold ContDiff ENNReal
noncomputable section

namespace Thurston

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S}

/-- After the classical flat disc and conformal band formulas, the
actual long-cylinder images form a finite family with the usual
bound from disjoint distinct marked classes. -/
theorem exists_finite_long_maximal_flatCylinder_images
    (m : MarkedStructure S)
    {π : ℂ → m.carrier} (hπ : MS.IsHoloDiscCover (m.markImage A : Set m.carrier) π)
    (hFill : ∀ a ∈ m.markImage A,
      (∃ p : ℂ → m.carrier, MS.IsHoloDiscCover ((m.markImage A : Set m.carrier) \ {a}) p) ∨
      ∃ p : ℂ → ↥(((m.markImage A : Set m.carrier) \ {a})ᶜ), IsCoveringMap p ∧ Surjective p)
    {q : puncturedOpens (m.markImage A) → ℂ → ℂ} (hq : IsHolQuadDiff q)
    (hAngle : ∀ v : ℂ, ‖v‖ = 1 → FlatDiscAngleFormula (v • q))
    (hBands : HasConformalBandsBetweenFlatCores q)
    {K : ℝ≥0∞} (hK : 1 < K) {r : ℕ} (hPack : CurveClassPackingBound A r) :
    ∃ cyl : Finset (Set (puncturedOpens (m.markImage A))), cyl.card ≤ r ∧
      (∀ U ∈ cyl, ∃ v : ℂ, ‖v‖ = 1 ∧ ∃ D : FlatCylChart (v • q),
        D.IsMaximal ∧ K < D.annulus.mod ∧ D.annulus.image = U) ∧
      (⋃ U ∈ cyl, U) = longMaximalFlatCylinderRegion q K := by
  classical
  let Y := puncturedOpens (m.markImage A)
  let I := {U : Set Y // ∃ v : ℂ, ‖v‖ = 1 ∧ ∃ D : FlatCylChart (v • q),
    D.IsMaximal ∧ K < D.annulus.mod ∧ D.annulus.image = U}
  choose v hv D hD hMod hImage using fun i : I => i.2
  let T := m.puncturedMarking A
  let β (i : I) := (T.symm : C(Y, puncturedOpens A)).comp (D i).annulus.core
  have hβ (i : I) : (T : C(puncturedOpens A, Y)).comp (β i) = (D i).annulus.core :=
    ContinuousMap.ext fun x => T.apply_symm_apply ((D i).annulus.core x)
  have hqd (i : I) : IsHolQuadDiff (v i • q) := (holQuadDiffSubmodule _).smul_mem _ hq
  have hEss (i : I) := (D i).isEssentialLoop_core_of_holoDiscCover hπ (hqd i)
  have hPer (i : I) := (D i).not_isPeripheralLoop_core_of_flatDiscAngleFormula hπ hFill (hqd i)
    (hAngle (v i) (hv i))
  have hβP (i : I) : ¬ IsPeripheralLoop A (β i) := by
    intro h
    exact hPer i (IsPeriphVia.of_homeomorph T.symm m.marking.symm (fun y => rfl)
      (fun x hx => (m.mem_markImage A x).2 hx) h)
  let c (i : I) : CurveRep A := ⟨β i, T.symm.injective.comp (D i).annulus.core_injective,
    isEssentialLoop_comp_homeomorph T.symm (hEss i), hβP i⟩
  let γ (i : I) : SimpleClass A := Quotient.mk _ (c i)
  have hγi : Injective γ := by
    intro i j h
    have hC := (Quotient.exact h : UnorientedHomotopic (β i) (β j)).comp_target
      (T : C(puncturedOpens A, Y))
    rw [hβ, hβ] at hC
    have he := long_maximal_cylinder_image_eq_of_core_homotopic hπ hq hBands (hv i) (hv j)
      (D i) (D j) (hD i) (hD j) (hK.trans (hMod i)) (hK.trans (hMod j)) hC
    exact Subtype.ext ((hImage i).symm.trans (he.trans (hImage j)))
  have hDisj (i j : I) (hij : i ≠ j) : Disjoint (D i).annulus.image (D j).annulus.image := by
    rcases (D i).image_eq_or_disjoint_of_one_lt_mod hπ hq (hv i) (hv j) (D j) (hD i) (hD j)
      (hK.trans (hMod i)) (hK.trans (hMod j)) with he | hd
    · exact (hij (Subtype.ext ((hImage i).symm.trans (he.trans (hImage j))))).elim
    · exact hd
  have hCore (i : I) (t : Circle) : (D i).annulus.core t ∈ (D i).annulus.image := by
    let B := (D i).annulus
    change B.e ((B.coreRadius : ℂ) * (t : ℂ)) ∈ B.image
    exact mem_image_of_mem B.e (B.mem_dom_of_norm B.coreRadius_mem t)
  have hzero (i j : I) (hij : i ≠ j) : (γ i).int (γ j) = 0 := by
    change loopInt (β i) (β j) = 0
    apply loopInt_eq_zero_iff_exists_disjoint.2
    refine ⟨β i, β j, ContinuousMap.Homotopic.refl _, ContinuousMap.Homotopic.refl _, ?_⟩
    apply Set.disjoint_left.2
    rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
    have he : (D j).annulus.core t = (D i).annulus.core s := T.symm.injective ht
    exact Set.disjoint_left.1 (hDisj i j hij) (hCore i s) (he ▸ hCore j t)
  have hPair : (range γ).Pairwise (fun a b => a.int b = 0) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    exact hzero i j (fun he => hij (congrArg γ he))
  letI : Fintype (range γ) := (finite_of_pairwise_simpleClass_int_eq_zero hPack hPair).fintype
  letI : Finite I := Finite.of_injective (fun i => (⟨γ i, mem_range_self i⟩ : range γ))
    (fun i j h => hγi (congrArg Subtype.val h))
  letI : Fintype I := Fintype.ofFinite I
  let j := (Fintype.equivFin I).symm
  have hCard : Fintype.card I ≤ r := hPack _ (γ ∘ j) (hγi.comp j.injective)
    (fun i k h => hzero (j i) (j k) (fun e => h (j.injective e)))
  let cyl : Finset (Set Y) := Finset.univ.image (fun i : I => (i : Set Y))
  refine ⟨cyl, (Finset.card_image_le).trans hCard, ?_, ?_⟩
  · intro U hU
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hU
    exact i.2
  · ext x
    simp only [mem_iUnion, exists_prop]
    constructor
    · rintro ⟨U, hU, hx⟩
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hU
      exact ⟨v i, hv i, D i, hD i, hMod i, (hImage i).symm ▸ hx⟩
    · rintro ⟨w, hw, E, hE, hM, hx⟩
      let i : I := ⟨E.annulus.image, w, hw, E, hE, hM, rfl⟩
      exact ⟨E.annulus.image, Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩, hx⟩

end Thurston

