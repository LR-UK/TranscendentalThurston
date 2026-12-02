module

public import Thurston.Levy.MarkedCapCycle
public import Thurston.Levy.CapLocalOrder

@[expose] public section

/-! # Local cap models supply the degree count in the marked Levy argument -/

open Set Filter Topology Finset SurfaceDynamics LiZhongQC
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

/-- Matching a meromorphic differential with its power pullback on the
punctured chart is enough to identify the orders of the filled caps. -/
theorem cap_order_add_two_eq_of_power_model {q q' : ℂ → ℂ}
    (hq : MeromorphicAt q 0) {m m' : ℤ}
    (hm : meromorphicOrderAt q 0 = (m : WithTop ℤ))
    (hm' : meromorphicOrderAt q' 0 = (m' : WithTop ℤ))
    {d : ℕ} (hd : 0 < d) {c : ℂ} (hc : c ≠ 0)
    (h : q' =ᶠ[𝓝[≠] (0 : ℂ)] fun z => c * (q (z ^ d) * deriv (fun w : ℂ => w ^ d) z ^ 2)) :
    m' + 2 = (d : ℤ) * (m + 2) := by
  have he := hm'.symm.trans ((meromorphicOrderAt_congr h).trans
    (meromorphicOrderAt_quadratic_power_pullback hq hm hd hc))
  have h' : m' = (d : ℤ) * (m + 2) - 2 := WithTop.coe_injective he
  linarith

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  {A : Finset S} {f : LocalMap S}
  (hA : ∀ x : f.source, (x : S) ∈ (A : Set S) → f.map x ∈ (A : Set S))

/-- From the actual marked cap lifts, their meromorphic power models and
the boundary turning count on the final complementary region, produce
a degree-one cycle with distinct marked classes. -/
theorem hasLevyCycle_of_meromorphic_cap_models
    (β : ℕ → CurveRep A) (q : ℕ → ℂ → ℂ) (d : ℕ → ℕ) (m : ℕ → ℤ)
    {r D : ℕ} (hpack : CurveClassPackingBound A r)
    (hdisj : ∀ i j, loopInt (β i).loop (β j).loop = 0)
    (hlift : ∀ j < r * (1 + Nat.log 2 D), ∃ L : GeometricLiftsInClass hA 1 (β (j + 1)) (β j),
      L.1.choose.degree = d j)
    (hpos : ∀ j < r * (1 + Nat.log 2 D), 0 < d j)
    (hq : ∀ j < r * (1 + Nat.log 2 D), MeromorphicAt (q j) 0)
    (hm : ∀ j ≤ r * (1 + Nat.log 2 D), meromorphicOrderAt (q j) 0 = (m j : WithTop ℤ))
    (hsimple : ∀ j ≤ r * (1 + Nat.log 2 D), -1 ≤ m j)
    (hmodel : ∀ j < r * (1 + Nat.log 2 D), ∃ c : ℂ, c ≠ 0 ∧
      q (j + 1) =ᶠ[𝓝[≠] (0 : ℂ)]
        fun z => c * (q j (z ^ d j) * deriv (fun w : ℂ => w ^ d j) z ^ 2))
    {ι : Type*} (B : Finset ι) (u : ι → ℤ) {χ C : ℤ}
    (hχ : χ ≤ 1) (hC : C ≤ (D : ℤ) - 2)
    (hB : ∀ j ∈ B, 1 ≤ u j) (hturn : ∑ j ∈ B, u j = 2 * χ + C)
    {b : ι} (hb : b ∈ B) (hu : u b = m (r * (1 + Nat.log 2 D)) + 2) :
    HasLevyCycle hA := by
  classical
  refine hasLevyCycle_of_ordered_cap_lifts hA β d m hpack hdisj hlift hpos
    (fun j hj => by linarith [hsimple j hj]) ?_ ?_
  · intro j hj
    obtain ⟨c, hc, hpower⟩ := hmodel j hj
    exact cap_order_add_two_eq_of_power_model (hq j hj) (hm j hj.le)
      (hm (j + 1) (by omega)) (hpos j hj) hc hpower
  · have hrest : 0 ≤ ∑ j ∈ B.erase b, u j :=
      Finset.sum_nonneg fun j hj => by linarith [hB j (Finset.mem_of_mem_erase hj)]
    have hadd := Finset.add_sum_erase B u hb
    linarith

/-- The same meromorphic cap data give a Levy family with its predecessor map. -/
theorem exists_levyFamily_of_meromorphic_cap_models
    (β : ℕ → CurveRep A) (q : ℕ → ℂ → ℂ) (d : ℕ → ℕ) (m : ℕ → ℤ)
    {r D : ℕ} (hpack : CurveClassPackingBound A r)
    (hdisj : ∀ i j, loopInt (β i).loop (β j).loop = 0)
    (hlift : ∀ j < r * (1 + Nat.log 2 D), ∃ L : GeometricLiftsInClass hA 1 (β (j + 1)) (β j),
      L.1.choose.degree = d j)
    (hpos : ∀ j < r * (1 + Nat.log 2 D), 0 < d j)
    (hq : ∀ j < r * (1 + Nat.log 2 D), MeromorphicAt (q j) 0)
    (hm : ∀ j ≤ r * (1 + Nat.log 2 D), meromorphicOrderAt (q j) 0 = (m j : WithTop ℤ))
    (hsimple : ∀ j ≤ r * (1 + Nat.log 2 D), -1 ≤ m j)
    (hmodel : ∀ j < r * (1 + Nat.log 2 D), ∃ c : ℂ, c ≠ 0 ∧
      q (j + 1) =ᶠ[𝓝[≠] (0 : ℂ)]
        fun z => c * (q j (z ^ d j) * deriv (fun w : ℂ => w ^ d j) z ^ 2))
    {ι : Type*} (B : Finset ι) (u : ι → ℤ) {χ C : ℤ}
    (hχ : χ ≤ 1) (hC : C ≤ (D : ℤ) - 2)
    (hB : ∀ j ∈ B, 1 ≤ u j) (hturn : ∑ j ∈ B, u j = 2 * χ + C)
    {b : ι} (hb : b ∈ B) (hu : u b = m (r * (1 + Nat.log 2 D)) + 2) :
    ∃ g : ℕ, 0 < g ∧ ∃ (c : Fin g → CurveRep A) (next : Fin g → Fin g),
      Function.Injective (fun j => (Quotient.mk _ (c j) : SimpleClass A)) ∧ IsLevyFamily hA c next := by
  obtain ⟨g, hg, c, hi, hc⟩ := hasLevyCycle_of_meromorphic_cap_models hA β q d m hpack hdisj hlift
    hpos hq hm hsimple hmodel B u hχ hC hB hturn hb hu
  exact ⟨g, hg, c, cyclicPredecessor, hi, hc⟩

end Thurston
