module

public import Thurston.Modulus.MarkedModulus

@[expose] public section

/-! # Measured foliations as intersection functions (model (A), definitions)

Maintainer decision (2026-11-26): measured foliations are **intersection functions on essential,
nonperipheral, unoriented simple curve classes** of `S ∖ A`, with the zero foliation included, and

  `N_X(F)² = sup_β i(F,β)² Mod_X(β)`.

* `IsSimpleLoop`, `IsEssentialLoop`, `IsPeripheralLoop`: loops in the punctured surface
  `S ∖ A = puncturedOpens A`. A loop is peripheral if it can be homotoped into every neighbourhood
  of some mark.
* `UnorientedHomotopic`: free homotopy up to orientation, an equivalence relation.
* `CurveRep A`: essential, nonperipheral simple loops. `SimpleClass A`: their unoriented free
  homotopy classes.
* `loopInt`, `SimpleClass.int`: the geometric intersection number `i(α,β)`, the least number of
  intersection pairs over representatives.
* `MF A`: the closure of the weighted simple curves `t·i(α,·)` in `[0,∞]^{SimpleClass A}`, together
  with `0`.
* `SimpleClass.mod m`: `Mod_m(β)` on classes, via `markedMod` (single-annulus `curveMod`).
* `normSq m F = sup_β F(β)² Mod_m(β)`.
* `normSq_le_exp_teichDist`: the **Lipschitz bound** `N_{m₁}(F)² ≤ e^{2 d(m₁,m₂)} N_{m₂}(F)²`
  (`lip` in `FoliationData`).

Only `i(F, β)` for a *simple test curve* `β` is part of the definition. A symmetric pairing
`i(F,H)` of two foliations, the inequality `i(F,H) ≤ N_X(F) N_X(H)` and the attainment of the dual
maximum need separate proofs (maintainer's correction, 2026-11-26).
-/

universe u

open Set Filter Topology TopologicalSpace LiZhongQC
open scoped ENNReal NNReal Manifold ContDiff

noncomputable section

namespace Thurston

section Loops

variable {Y : Type*} [TopologicalSpace Y]

/-- A simple loop. -/
def IsSimpleLoop (γ : C(Circle, Y)) : Prop := Function.Injective γ

/-- An essential loop: not freely homotopic to a constant. -/
def IsEssentialLoop (γ : C(Circle, Y)) : Prop :=
  ∀ y : Y, ¬ γ.Homotopic (ContinuousMap.const Circle y)

/-- Free homotopy up to orientation. -/
def UnorientedHomotopic (γ γ' : C(Circle, Y)) : Prop :=
  γ.Homotopic γ' ∨ γ.Homotopic (reverseLoop γ')

namespace UnorientedHomotopic

theorem refl (γ : C(Circle, Y)) : UnorientedHomotopic γ γ :=
  Or.inl (ContinuousMap.Homotopic.refl γ)

theorem symm {γ γ' : C(Circle, Y)} (h : UnorientedHomotopic γ γ') : UnorientedHomotopic γ' γ := by
  rcases h with h | h
  · exact Or.inl h.symm
  · right
    have := homotopic_reverseLoop h.symm
    rwa [reverseLoop_reverseLoop] at this

theorem trans {γ₁ γ₂ γ₃ : C(Circle, Y)} (h₁ : UnorientedHomotopic γ₁ γ₂)
    (h₂ : UnorientedHomotopic γ₂ γ₃) : UnorientedHomotopic γ₁ γ₃ := by
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exact Or.inl (h₁.trans h₂)
  · exact Or.inr (h₁.trans h₂)
  · exact Or.inr (h₁.trans (homotopic_reverseLoop h₂))
  · left
    have := h₁.trans (homotopic_reverseLoop h₂)
    rwa [reverseLoop_reverseLoop] at this

end UnorientedHomotopic

/-- The unoriented free homotopy class of `γ`, as a set of loops. -/
def loopClass (γ : C(Circle, Y)) : Set C(Circle, Y) := {γ' | UnorientedHomotopic γ' γ}

theorem loopClass_eq {γ₁ γ₂ : C(Circle, Y)} (h : UnorientedHomotopic γ₁ γ₂) :
    loopClass γ₁ = loopClass γ₂ :=
  Set.ext fun _ => ⟨fun h' => h'.trans h, fun h' => h'.trans h.symm⟩

/-- **Geometric intersection number** of two loops: the least number of intersection pairs
`(s, t)` with `α'(s) = β'(t)` over representatives of the unoriented classes. -/
def loopInt (α β : C(Circle, Y)) : ℕ∞ :=
  ⨅ α' ∈ loopClass α, ⨅ β' ∈ loopClass β, {p : Circle × Circle | α' p.1 = β' p.2}.encard

theorem loopInt_congr {α₁ α₂ β₁ β₂ : C(Circle, Y)} (hα : UnorientedHomotopic α₁ α₂)
    (hβ : UnorientedHomotopic β₁ β₂) : loopInt α₁ β₁ = loopInt α₂ β₂ := by
  unfold loopInt; rw [loopClass_eq hα, loopClass_eq hβ]

theorem loopInt_comm (α β : C(Circle, Y)) : loopInt α β = loopInt β α := by
  unfold loopInt
  rw [iInf₂_comm]
  refine iInf_congr fun β' => iInf_congr fun _ => iInf_congr fun α' => iInf_congr fun _ => ?_
  refine Set.encard_congr (Equiv.subtypeEquiv (Equiv.prodComm _ _) fun p => ?_)
  simp [eq_comm]

end Loops

section Classes

variable {S : Type u} [TopologicalSpace S] [T2Space S] (A : Finset S)

/-- A loop in `S ∖ A` is **peripheral** if it can be freely homotoped into every neighbourhood of
some mark. -/
def IsPeripheralLoop (γ : C(Circle, puncturedOpens A)) : Prop :=
  ∃ a ∈ A, ∀ U ∈ 𝓝 a, ∃ γ' : C(Circle, puncturedOpens A),
    γ'.Homotopic γ ∧ ∀ t, (γ' t : S) ∈ U

/-- An essential, nonperipheral simple loop in `S ∖ A`. -/
structure CurveRep where
  loop : C(Circle, puncturedOpens A)
  simple : IsSimpleLoop loop
  essential : IsEssentialLoop loop
  nonperipheral : ¬ IsPeripheralLoop A loop

/-- Unoriented free homotopy of curve representatives. -/
instance curveSetoid : Setoid (CurveRep A) where
  r α β := UnorientedHomotopic α.loop β.loop
  iseqv := ⟨fun α => .refl _, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

/-- **Simple curve classes**: essential, nonperipheral, unoriented simple closed curves of
`S ∖ A`, up to free homotopy. -/
def SimpleClass : Type u := Quotient (curveSetoid A)

variable {A}

/-- The geometric intersection number of two simple classes. -/
def SimpleClass.int : SimpleClass A → SimpleClass A → ℕ∞ :=
  Quotient.lift₂ (fun α β : CurveRep A => loopInt α.loop β.loop)
    fun _ _ _ _ h₁ h₂ => loopInt_congr h₁ h₂

theorem SimpleClass.int_comm (α β : SimpleClass A) : α.int β = β.int α := by
  induction α using Quotient.inductionOn with
  | h a =>
  induction β using Quotient.inductionOn with
  | h b => exact loopInt_comm _ _

variable (A)

/-- The weighted simple curve `t·α`, as an intersection function. -/
def weightedCurve (t : ℝ≥0) (α : SimpleClass A) : SimpleClass A → ℝ≥0∞ :=
  fun β => (t : ℝ≥0∞) * (α.int β : ℝ≥0∞)

/-- **Measured foliations** (model (A)): the closure of the weighted simple curves among
intersection functions, together with the zero foliation. -/
def MF : Set (SimpleClass A → ℝ≥0∞) :=
  closure (range fun p : ℝ≥0 × SimpleClass A => weightedCurve A p.1 p.2) ∪ {0}

theorem zero_mem_MF : (0 : SimpleClass A → ℝ≥0∞) ∈ MF A := Or.inr rfl

theorem weightedCurve_mem_MF (t : ℝ≥0) (α : SimpleClass A) : weightedCurve A t α ∈ MF A :=
  Or.inl (subset_closure ⟨(t, α), rfl⟩)

end Classes

section Norm

variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S}

/-- `Mod_m(β)` on simple classes. -/
def SimpleClass.mod (m : MarkedStructure S) : SimpleClass A → ℝ≥0∞ :=
  Quotient.lift (fun α : CurveRep A => markedMod A m α.loop) fun α β h => by
    rcases h with h | h
    · exact markedMod_congr m h
    · rw [markedMod_congr m h, markedMod_reverse]

theorem SimpleClass.mod_mk (m : MarkedStructure S) (α : CurveRep A) :
    SimpleClass.mod m (Quotient.mk _ α : SimpleClass A) = markedMod A m α.loop := rfl

/-- `N_m(F)² = sup_β F(β)² Mod_m(β)`. -/
def normSq (m : MarkedStructure S) (F : SimpleClass A → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ β, F β ^ 2 * SimpleClass.mod m β

theorem le_normSq (m : MarkedStructure S) (F : SimpleClass A → ℝ≥0∞) (β : SimpleClass A) :
    F β ^ 2 * SimpleClass.mod m β ≤ normSq m F :=
  le_iSup (fun β => F β ^ 2 * SimpleClass.mod m β) β

theorem SimpleClass.mod_le_exp_teichDist (m₁ m₂ : MarkedStructure S) (β : SimpleClass A) :
    SimpleClass.mod m₁ β ≤ ENNReal.ofReal (Real.exp (2 * MarkedStructure.teichDist (A : Set S)
      m₁ m₂)) * SimpleClass.mod m₂ β := by
  induction β using Quotient.inductionOn with
  | h b => exact markedMod_le_exp_teichDist m₁ m₂ b.loop

/-- **The Lipschitz bound** `N_{m₁}(F)² ≤ e^{2 d(m₁,m₂)} N_{m₂}(F)²`. -/
theorem normSq_le_exp_teichDist (m₁ m₂ : MarkedStructure S) (F : SimpleClass A → ℝ≥0∞) :
    normSq m₁ F ≤ ENNReal.ofReal (Real.exp (2 * MarkedStructure.teichDist (A : Set S) m₁ m₂)) *
      normSq m₂ F := by
  refine iSup_le fun β => ?_
  calc F β ^ 2 * SimpleClass.mod m₁ β
      ≤ F β ^ 2 * (ENNReal.ofReal (Real.exp (2 * MarkedStructure.teichDist (A : Set S) m₁ m₂)) *
          SimpleClass.mod m₂ β) := by
        gcongr; exact SimpleClass.mod_le_exp_teichDist m₁ m₂ β
    _ = ENNReal.ofReal (Real.exp (2 * MarkedStructure.teichDist (A : Set S) m₁ m₂)) *
          (F β ^ 2 * SimpleClass.mod m₂ β) := by ring
    _ ≤ _ := by gcongr; exact le_normSq m₂ F β

end Norm


namespace Norm'

variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S}

/-- **Monotonicity of `N`** (used for `eq:cylinder-weight`): if `w · F₁ ≤ F₂` on every simple
class, then `w² N(F₁)² ≤ N(F₂)²`. With `F₂ = G` and `F₁` the core `γ` of a cylinder of weight `w`,
this is `w² N_X(γ)² ≤ N_X(G)²`. -/
theorem sq_mul_normSq_le (m : MarkedStructure S) {F₁ F₂ : SimpleClass A → ℝ≥0∞} {w : ℝ≥0∞}
    (h : ∀ β, w * F₁ β ≤ F₂ β) : w ^ 2 * normSq m F₁ ≤ normSq m F₂ := by
  unfold normSq
  rw [ENNReal.mul_iSup]
  refine iSup_le fun β => ?_
  calc w ^ 2 * (F₁ β ^ 2 * SimpleClass.mod m β) = (w * F₁ β) ^ 2 * SimpleClass.mod m β := by ring
    _ ≤ F₂ β ^ 2 * SimpleClass.mod m β := by gcongr; exact h β
    _ ≤ ⨆ β, F₂ β ^ 2 * SimpleClass.mod m β := le_iSup (fun β => F₂ β ^ 2 * SimpleClass.mod m β) β

end Norm'

end Thurston
