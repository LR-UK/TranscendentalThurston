module

public import Thurston.Levy.QuadraticDivisor

@[expose] public section

/-! # The total zero order on a surface with at most simple marked poles -/

open Set Filter Topology LiZhongQC
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

/-- A divisor with poles of order at most one in the finite marked set
has total positive order at most the sum of its degree and the mark count. -/
theorem sum_positive_order_le_degree_add_mark_count {X : Type*} (Q : LiZhongQC.Divisor X)
    (A : Finset X) (hA : ∀ x, x ∉ A → 0 ≤ Q x) (hsimple : ∀ x, -1 ≤ Q x) :
    (∑ x ∈ Q.support, max (Q x) 0) ≤ Q.deg + (A.card : ℤ) := by
  classical
  let d (x : X) : ℤ := if x ∈ A then 1 else 0
  have hle (x : X) : max (Q x) 0 ≤ Q x + d x := by
    by_cases h : x ∈ A
    · simp only [d, ite_eq_left h, max_le_iff]
      constructor <;> linarith [hsimple x]
    · simp [d, h, max_eq_left (hA x h)]
  have hsum : (∑ x ∈ Q.support, d x) ≤ (A.card : ℤ) := by
    change (∑ x ∈ Q.support, if x ∈ A then (1 : ℤ) else 0) ≤ _
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast Finset.card_le_card (fun a h => (Finset.mem_filter.mp h).2)
  calc (∑ x ∈ Q.support, max (Q x) 0) ≤ ∑ x ∈ Q.support, (Q x + d x) :=
      Finset.sum_le_sum fun x _ => hle x
    _ = Q.deg + ∑ x ∈ Q.support, d x := by
      rw [Finset.sum_add_distrib]
      rfl
    _ ≤ Q.deg + (A.card : ℤ) := by
      simpa only [add_comm] using add_le_add_left hsum Q.deg

/-- On a closed genus-`g` surface, the differential's total zero order
is at most `4g - 4 + |A|` when its only poles are simple marked poles. -/
theorem exists_quadDivisor_positive_order_le {X : Type*} [TopologicalSpace X] [T2Space X]
    [ConnectedSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    {g : ℕ} (hX : HasGenus X g) {q : X → ℂ → ℂ} (hq : IsDiffFamily 2 0 q)
    (hqm : ∀ x, MeromorphicAt (q x) (chartAt ℂ x x))
    (hqfin : ∀ x, meromorphicOrderAt (q x) (chartAt ℂ x x) ≠ ⊤)
    (A : Finset X) (hA : ∀ x, x ∉ A → 0 ≤ meromorphicOrderAt (q x) (chartAt ℂ x x))
    (hsimple : ∀ x, -1 ≤ meromorphicOrderAt (q x) (chartAt ℂ x x)) :
    ∃ Q : LiZhongQC.Divisor X,
      (∀ x, (Q x : WithTop ℤ) = meromorphicOrderAt (q x) (chartAt ℂ x x)) ∧
      (∑ x ∈ Q.support, max (Q x) 0) ≤ 4 * (g : ℤ) - 4 + (A.card : ℤ) := by
  obtain ⟨Q, hdeg, hQ⟩ := exists_quadDivisor_degree hX hq hqm hqfin
  have hQA (x : X) (hx : x ∉ A) : 0 ≤ Q x := by
    have h := hA x hx
    rw [← hQ x] at h
    exact WithTop.coe_le_coe.mp h
  have hQs (x : X) : -1 ≤ Q x := by
    have h := hsimple x
    rw [← hQ x] at h
    exact WithTop.coe_le_coe.mp h
  exact ⟨Q, hQ, hdeg ▸ sum_positive_order_le_degree_add_mark_count Q A hQA hQs⟩

/-- A quadratic divisor of degree minus four with only simple poles
has at least four poles. -/
theorem four_le_number_of_simple_poles {X : Type*} (Q : LiZhongQC.Divisor X)
    (hdeg : Q.deg = -4) (hsimple : ∀ x, -1 ≤ Q x) :
    4 ≤ (Q.support.filter fun x => Q x < 0).card := by
  classical
  let A := Q.support.filter fun x => Q x < 0
  have hA (x : X) (hx : x ∉ A) : 0 ≤ Q x := by
    by_contra! hn
    apply hx
    exact Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 hn.ne, hn⟩
  have h := sum_positive_order_le_degree_add_mark_count Q A hA hsimple
  rw [hdeg] at h
  have hpos : 0 ≤ ∑ x ∈ Q.support, max (Q x) 0 :=
    Finset.sum_nonneg fun x _ => le_max_right (Q x) 0
  exact_mod_cast (show (4 : ℤ) ≤ (A.card : ℤ) by linarith)

end Thurston
