module

public import Thurston.Obstruction.StableDescendantFamily
public import Thurston.Modulus.WeightedCurveFiniteness

@[expose] public section

/-! # Large cylinder moduli force zero intersection at the same marked surface -/

open Set Function LiZhongQC
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S}

/-- The strict modulus product threshold in a single marked structure forces
the two geometric intersection classes to have zero intersection. -/
theorem SimpleClass.int_eq_zero_of_one_lt_mod_product (m : MarkedStructure S)
    (α β : SimpleClass A)
    (hlarge : 1 < α.mod m * β.mod m) :
    α.int β = 0 := by
  by_contra hn
  have hi : (1 : ℝ≥0∞) ≤ (α.int β : ℝ≥0∞) := by
    exact_mod_cast (Order.one_le_iff_ne_zero.2 hn : (1 : ℕ∞) ≤ α.int β)
  have hs : (1 : ℝ≥0∞) ≤ (α.int β : ℝ≥0∞) ^ 2 := by
    simpa using pow_le_pow_left' hi 2
  have hle : α.mod m * β.mod m ≤ (α.int β : ℝ≥0∞) ^ 2 * α.mod m * β.mod m := by
    simpa using mul_le_mul' (mul_le_mul' hs (le_refl (α.mod m))) (le_refl (β.mod m))
  exact hlarge.not_ge (hle.trans (by simpa only [mul_assoc] using α.int_sq_mul_mod_product_le_one m β))

/-- Distinct core classes of long annuli have zero intersection; the
finite-type packing bound therefore applies to their actual chart images.
The geometric input for disjointness states that an intersection of the
two distinct images would force positive intersection of their core classes. -/
theorem disjoint_and_finite_long_annuli (m : MarkedStructure S)
    {ι : Type*} (D : ι → ConfAnnulus (puncturedOpens (m.markImage A)))
    (c : ι → CurveRep A)
    (hD : ∀ i, (D i).HasCore ((m.puncturedMarking A : C(_, _)).comp (c i).loop))
    (huniq : Injective (fun i => (Quotient.mk _ (c i) : SimpleClass A)))
    (hmod : ∀ i, 1 < (D i).mod)
    (hcross : ∀ i j, i ≠ j → ¬ Disjoint (D i).image (D j).image →
      SimpleClass.int (Quotient.mk _ (c i) : SimpleClass A) (Quotient.mk _ (c j)) ≠ 0)
    {r : ℕ} (hpack : CurveClassPackingBound A r) :
    Pairwise (fun i j => Disjoint (D i).image (D j).image) ∧
      ∃ F : Fintype ι, letI : Fintype ι := F; Fintype.card ι ≤ r := by
  classical
  let γ (i : ι) : SimpleClass A := Quotient.mk _ (c i)
  have hlarge (i : ι) : 1 < (γ i).mod m := by
    apply (hmod i).trans_le
    exact le_iSup_of_le (D i) (le_iSup_of_le (hD i) le_rfl)
  have hz (i j : ι) : (γ i).int (γ j) = 0 := by
    apply (γ i).int_eq_zero_of_one_lt_mod_product m (γ j)
    have hprod : (γ i).mod m ≤ (γ i).mod m * (γ j).mod m := by
      simpa only [mul_one] using mul_le_mul' (le_refl ((γ i).mod m)) (hlarge j).le
    exact (hlarge i).trans_le hprod
  have hdisj : Pairwise (fun i j => Disjoint (D i).image (D j).image) := by
    intro i j hij
    by_contra h
    exact hcross i j hij h (hz i j)
  have hpair : (range γ).Pairwise (fun a b => a.int b = 0) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
    exact hz i j
  have hf : (range γ).Finite := finite_of_pairwise_simpleClass_int_eq_zero hpack hpair
  let e : ι ↪ range γ := ⟨fun i => ⟨γ i, mem_range_self _⟩,
    fun _ _ h => huniq (congrArg Subtype.val h)⟩
  letI : Fintype (range γ) := hf.fintype
  letI : Finite ι := Finite.of_injective e e.injective
  letI F : Fintype ι := Fintype.ofFinite ι
  let u := (Fintype.equivFin ι).symm
  exact ⟨hdisj, F, hpack _ (γ ∘ u) (huniq.comp u.injective) (fun i j _ => hz (u i) (u j))⟩

end Thurston
