module

public import Thurston.Teichmuller.QC
public import Thurston.Teichmuller.Isotopy
public import Mathlib.Geometry.Manifold.Diffeomorph

@[expose] public section

/-! # The marked Teichmüller space `Teich(S, A)`

§2 of the manuscript: "A point `X` of `Teich(S, A)` is a marked complex structure on `S`, up to
conformal equivalence by a map in the prescribed isotopy class."

* A **marked structure** on `S` is a Riemann surface `X` (a space modelled on `ℂ` with holomorphic
  transition maps, `IsManifold 𝓘(ℂ) ω`) together with a quasiconformal homeomorphism, the
  marking, `φ : S ≃ₜ X`. Compactness and connectedness of `X` follow from those of `S`.
* Two marked structures `(X₁, φ₁)` and `(X₂, φ₂)` are **equivalent relative to `A`** if there is a
  biholomorphism `c : X₁ → X₂` (Mathlib's `Diffeomorph` of class `ω` over `ℂ`) such that
  `φ₂⁻¹ ∘ c ∘ φ₁` is isotopic to the identity relative to `A`. Equivalently `c ∘ φ₁` is isotopic to
  `φ₂` relative to `A`, as in the manuscript.
* `Teich S A` is the quotient.

The marks are fixed individually by the isotopies, so each mark keeps its label: equivalent marked
structures `(X₁, φ₁) ~ (X₂, φ₂)` via `c` satisfy `c (φ₁ a) = φ₂ a` for every `a ∈ A`
(`MarkedStructure.Equiv.apply_marking`).
-/

universe u

open scoped Manifold ContDiff

namespace Thurston

/-- A marked complex structure on `S`: a Riemann surface with a quasiconformal marking. -/
structure MarkedStructure (S : Type u) [TopologicalSpace S] [ChartedSpace ℂ S] where
  /-- The Riemann surface `X`. -/
  carrier : Type u
  [instTopologicalSpace : TopologicalSpace carrier]
  [instChartedSpace : ChartedSpace ℂ carrier]
  [instIsManifold : IsManifold 𝓘(ℂ) ω carrier]
  /-- The marking `φ : S → X`. -/
  marking : S ≃ₜ carrier
  isQuasiconformal : IsQuasiconformal marking

attribute [instance] MarkedStructure.instTopologicalSpace MarkedStructure.instChartedSpace
  MarkedStructure.instIsManifold

variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S]

namespace MarkedStructure

/-- `(X₁, φ₁) ~ (X₂, φ₂)` relative to `A`: a biholomorphism `c : X₁ → X₂` with
`φ₂⁻¹ ∘ c ∘ φ₁` isotopic to the identity relative to `A`. -/
def Equiv (A : Set S) (m₁ m₂ : MarkedStructure S) : Prop :=
  ∃ c : m₁.carrier ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ m₂.carrier,
    IsotopicToIdRel A ((m₁.marking.trans c.toHomeomorph).trans m₂.marking.symm)

variable {A : Set S}

theorem Equiv.refl (m : MarkedStructure S) : Equiv A m m :=
  ⟨Diffeomorph.refl 𝓘(ℂ) m.carrier ω, (IsotopicToIdRel.refl A).congr fun x => by simp⟩

theorem Equiv.symm {m₁ m₂ : MarkedStructure S} (h : Equiv A m₁ m₂) : Equiv A m₂ m₁ := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c.symm, hc.symm.congr fun x => ?_⟩
  simp [Homeomorph.symm_trans_apply]

theorem Equiv.trans {m₁ m₂ m₃ : MarkedStructure S} (h₁₂ : Equiv A m₁ m₂)
    (h₂₃ : Equiv A m₂ m₃) : Equiv A m₁ m₃ := by
  obtain ⟨c₁, hc₁⟩ := h₁₂
  obtain ⟨c₂, hc₂⟩ := h₂₃
  refine ⟨c₁.trans c₂, (hc₁.trans hc₂).congr fun x => ?_⟩
  simp

/-- Equivalence relative to `A` preserves each labelled mark. -/
theorem Equiv.apply_marking {m₁ m₂ : MarkedStructure S}
    {c : m₁.carrier ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ m₂.carrier}
    (hc : IsotopicToIdRel A ((m₁.marking.trans c.toHomeomorph).trans m₂.marking.symm))
    {a : S} (ha : a ∈ A) : c (m₁.marking a) = m₂.marking a := by
  have h := hc.apply_eq ha
  simp only [Homeomorph.trans_apply, Diffeomorph.coe_toHomeomorph] at h
  calc c (m₁.marking a) = m₂.marking (m₂.marking.symm (c (m₁.marking a))) :=
        (Homeomorph.apply_symm_apply _ _).symm
    _ = m₂.marking a := by rw [h]

/-- The setoid of marked structures relative to `A`. -/
def setoid (S : Type u) [TopologicalSpace S] [ChartedSpace ℂ S] (A : Set S) :
    Setoid (MarkedStructure S) where
  r := Equiv A
  iseqv := ⟨Equiv.refl, Equiv.symm, Equiv.trans⟩

/-- The reference structure: `S` itself with the identity marking. -/
def base (S : Type u) [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] :
    MarkedStructure S where
  carrier := S
  marking := Homeomorph.refl S
  isQuasiconformal := isQuasiconformal_refl

end MarkedStructure

/-- The Teichmüller space `Teich(S, A)` of marked complex structures on `S`, relative to the
labelled marks `A`. -/
def Teich (S : Type u) [TopologicalSpace S] [ChartedSpace ℂ S] (A : Set S) : Type (u + 1) :=
  Quotient (MarkedStructure.setoid S A)

/-- The base point of `Teich(S, A)`, given by the complex structure of `S` itself. -/
def Teich.base (S : Type u) [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    (A : Set S) : Teich S A :=
  Quotient.mk _ (MarkedStructure.base S)

instance (S : Type u) [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    (A : Set S) : Nonempty (Teich S A) :=
  ⟨Teich.base S A⟩

end Thurston
