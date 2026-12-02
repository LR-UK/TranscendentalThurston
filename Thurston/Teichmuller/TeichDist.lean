module

public import Thurston.Teichmuller.QCCalculus
public import Thurston.Teichmuller.Marked
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

@[expose] public section

/-! # The Teichmüller distance on marked structures

`(X₁, φ₁)` and `(X₂, φ₂)` are **`K`-comparable** relative to `A` (`KComparable A K m₁ m₂`) if some
`K`-quasiconformal homeomorphism `c : X₁ → X₂` lies in the marking class: `φ₂⁻¹ ∘ c ∘ φ₁` is
isotopic to the identity relative to `A`. The **Teichmüller distance** is
`teichDist A m₁ m₂ = ½ log inf {K | K-comparable}`.

* `KComparable.refl`, `.symm`, `.trans` (dilatations multiply), `Equiv.kComparable_one`.
* `teichDist_self`, `teichDist_comm`, `teichDist_triangle`, `teichDist_le`.
* `teichDist_congr_right`: it depends only on the classes in `Teich(S, A)`.

**Not proved here:** `teichDist = 0 ⇒ Equiv`. That is Teichmüller's existence and uniqueness
theorem (STATUS open point 8). Until then `teichDist` is a pseudometric.
-/

universe u

open Set
open scoped Manifold

noncomputable section

namespace Thurston

namespace MarkedStructure

variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S] {A : Set S}

/-- A `K`-quasiconformal comparison in the marking class. -/
def KComparable (A : Set S) (K : ℝ) (m₁ m₂ : MarkedStructure S) : Prop :=
  ∃ c : m₁.carrier ≃ₜ m₂.carrier, IsKQuasiconformal K c ∧
    IsotopicToIdRel A ((m₁.marking.trans c).trans m₂.marking.symm)

theorem KComparable.one_le {K : ℝ} {m₁ m₂ : MarkedStructure S} (h : KComparable A K m₁ m₂) :
    1 ≤ K := by
  obtain ⟨c, hc, -⟩ := h
  exact hc.1

theorem KComparable.refl (m : MarkedStructure S) : KComparable A 1 m m :=
  ⟨Homeomorph.refl _, isKQuasiconformal_refl, (IsotopicToIdRel.refl A).congr fun x => by simp⟩

theorem KComparable.symm {K : ℝ} {m₁ m₂ : MarkedStructure S} (h : KComparable A K m₁ m₂) :
    KComparable A K m₂ m₁ := by
  obtain ⟨c, hc, hi⟩ := h
  refine ⟨c.symm, hc.symm, hi.symm.congr fun x => ?_⟩
  simp [Homeomorph.symm_trans_apply]

theorem KComparable.trans {K₁ K₂ : ℝ} {m₁ m₂ m₃ : MarkedStructure S}
    (h₁₂ : KComparable A K₁ m₁ m₂) (h₂₃ : KComparable A K₂ m₂ m₃) :
    KComparable A (K₁ * K₂) m₁ m₃ := by
  obtain ⟨c₁, hc₁, hi₁⟩ := h₁₂
  obtain ⟨c₂, hc₂, hi₂⟩ := h₂₃
  refine ⟨c₁.trans c₂, hc₁.trans hc₂, (hi₁.trans hi₂).congr fun x => ?_⟩
  simp

/-- Equivalent marked structures are `1`-comparable. -/
theorem Equiv.kComparable_one {m₁ m₂ : MarkedStructure S} (h : Equiv A m₁ m₂) :
    KComparable A 1 m₁ m₂ := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c.toHomeomorph, isKQuasiconformal_one_of_biholomorph c, hc⟩

/-- Any two marked structures are comparable, through `φ₂ ∘ φ₁⁻¹`. -/
theorem exists_kComparable (m₁ m₂ : MarkedStructure S) : ∃ K, KComparable A K m₁ m₂ := by
  obtain ⟨K₁, h₁⟩ := m₁.isQuasiconformal
  obtain ⟨K₂, h₂⟩ := m₂.isQuasiconformal
  exact ⟨K₁ * K₂, m₁.marking.symm.trans m₂.marking, h₁.symm.trans h₂,
    (IsotopicToIdRel.refl A).congr fun x => by simp⟩

/-- The set of admissible dilatations. -/
def dilSet (A : Set S) (m₁ m₂ : MarkedStructure S) : Set ℝ := {K | KComparable A K m₁ m₂}

theorem dilSet_nonempty (m₁ m₂ : MarkedStructure S) : (dilSet A m₁ m₂).Nonempty :=
  exists_kComparable m₁ m₂

theorem dilSet_bddBelow (m₁ m₂ : MarkedStructure S) : BddBelow (dilSet A m₁ m₂) :=
  ⟨1, fun _ h => KComparable.one_le h⟩

/-- The extremal dilatation `inf K ≥ 1`. -/
def extDil (A : Set S) (m₁ m₂ : MarkedStructure S) : ℝ := sInf (dilSet A m₁ m₂)

theorem one_le_extDil (m₁ m₂ : MarkedStructure S) : 1 ≤ extDil A m₁ m₂ :=
  le_csInf (dilSet_nonempty m₁ m₂) fun _ h => KComparable.one_le h

theorem extDil_le {K : ℝ} {m₁ m₂ : MarkedStructure S} (h : KComparable A K m₁ m₂) :
    extDil A m₁ m₂ ≤ K :=
  csInf_le (dilSet_bddBelow m₁ m₂) h

theorem extDil_self (m : MarkedStructure S) : extDil A m m = 1 :=
  le_antisymm (extDil_le (KComparable.refl m)) (one_le_extDil m m)

theorem extDil_comm (m₁ m₂ : MarkedStructure S) : extDil A m₁ m₂ = extDil A m₂ m₁ := by
  have h : dilSet A m₁ m₂ = dilSet A m₂ m₁ :=
    Set.ext fun _ => ⟨KComparable.symm, KComparable.symm⟩
  simp only [extDil, h]

theorem extDil_triangle (m₁ m₂ m₃ : MarkedStructure S) :
    extDil A m₁ m₃ ≤ extDil A m₁ m₂ * extDil A m₂ m₃ := by
  have h12 := one_le_extDil (A := A) m₁ m₂
  -- for fixed `K₂`, `extDil₁₃ / K₂` is a lower bound of the `K₁`
  have hstep : ∀ K₂ ∈ dilSet A m₂ m₃, extDil A m₁ m₃ / extDil A m₁ m₂ ≤ K₂ := by
    intro K₂ hK₂
    have hK₂1 : 1 ≤ K₂ := KComparable.one_le hK₂
    have hlow : ∀ K₁ ∈ dilSet A m₁ m₂, extDil A m₁ m₃ / K₂ ≤ K₁ := by
      intro K₁ hK₁
      rw [div_le_iff₀ (by linarith)]
      exact extDil_le (KComparable.trans hK₁ hK₂)
    have h1 : extDil A m₁ m₃ / K₂ ≤ extDil A m₁ m₂ := le_csInf (dilSet_nonempty m₁ m₂) hlow
    rw [div_le_iff₀ (by linarith)]
    rw [div_le_iff₀ (by linarith)] at h1
    linarith [mul_comm K₂ (extDil A m₁ m₂)]
  have h2 : extDil A m₁ m₃ / extDil A m₁ m₂ ≤ extDil A m₂ m₃ :=
    le_csInf (dilSet_nonempty m₂ m₃) hstep
  rwa [div_le_iff₀ (by linarith), mul_comm] at h2

/-- **The Teichmüller distance** `½ log inf K`. -/
def teichDist (A : Set S) (m₁ m₂ : MarkedStructure S) : ℝ := Real.log (extDil A m₁ m₂) / 2

theorem teichDist_nonneg (m₁ m₂ : MarkedStructure S) : 0 ≤ teichDist A m₁ m₂ :=
  div_nonneg (Real.log_nonneg (one_le_extDil m₁ m₂)) zero_le_two

theorem teichDist_self (m : MarkedStructure S) : teichDist A m m = 0 := by
  simp [teichDist, extDil_self]

theorem teichDist_comm (m₁ m₂ : MarkedStructure S) : teichDist A m₁ m₂ = teichDist A m₂ m₁ := by
  simp only [teichDist, extDil_comm]

theorem teichDist_triangle (m₁ m₂ m₃ : MarkedStructure S) :
    teichDist A m₁ m₃ ≤ teichDist A m₁ m₂ + teichDist A m₂ m₃ := by
  have h1 := one_le_extDil (A := A) m₁ m₂
  have h2 := one_le_extDil (A := A) m₂ m₃
  have h3 := one_le_extDil (A := A) m₁ m₃
  have hlog : Real.log (extDil A m₁ m₃) ≤ Real.log (extDil A m₁ m₂) + Real.log (extDil A m₂ m₃) := by
    rw [← Real.log_mul (by linarith) (by linarith)]
    exact Real.log_le_log (by linarith) (extDil_triangle m₁ m₂ m₃)
  simp only [teichDist]
  linarith

theorem teichDist_le {K : ℝ} {m₁ m₂ : MarkedStructure S} (h : KComparable A K m₁ m₂) :
    teichDist A m₁ m₂ ≤ Real.log K / 2 := by
  have h1 := one_le_extDil (A := A) m₁ m₂
  have := Real.log_le_log (by linarith) (extDil_le h)
  simp only [teichDist]
  linarith

theorem teichDist_eq_zero_of_equiv {m₁ m₂ : MarkedStructure S} (h : Equiv A m₁ m₂) :
    teichDist A m₁ m₂ = 0 :=
  le_antisymm (by simpa using teichDist_le h.kComparable_one) (teichDist_nonneg m₁ m₂)

/-- The distance depends only on the class of the second argument. -/
theorem teichDist_congr_right {m₁ m₂ m₂' : MarkedStructure S} (h : Equiv A m₂ m₂') :
    teichDist A m₁ m₂ = teichDist A m₁ m₂' := by
  apply le_antisymm
  · calc teichDist A m₁ m₂ ≤ teichDist A m₁ m₂' + teichDist A m₂' m₂ := teichDist_triangle _ _ _
      _ = teichDist A m₁ m₂' := by rw [teichDist_eq_zero_of_equiv h.symm, add_zero]
  · calc teichDist A m₁ m₂' ≤ teichDist A m₁ m₂ + teichDist A m₂ m₂' := teichDist_triangle _ _ _
      _ = teichDist A m₁ m₂ := by rw [teichDist_eq_zero_of_equiv h, add_zero]

/-- The distance depends only on the class of the first argument. -/
theorem teichDist_congr_left {m₁ m₁' m₂ : MarkedStructure S} (h : Equiv A m₁ m₁') :
    teichDist A m₁ m₂ = teichDist A m₁' m₂ := by
  rw [teichDist_comm, teichDist_congr_right h, teichDist_comm]

end MarkedStructure

end Thurston

end
