module

public import Thurston.Topology.BandPieces
public import Thurston.Modulus.CurveModulus
public import LiZhongQC.Ch01.S02_DoublyConnected

@[expose] public section

/-! # A plane ring region embedded in a surface is a conformal annulus (band route A, P3)

* `ringRegion_nondegenerate`: the complementary components of a ring region are not points.
* `exists_confAnnulus_of_injOn`: let `Ω ⊆ ℂ` be doubly connected with non-degenerate complementary
  components, and `p` holomorphic and injective on `Ω` with values in a Riemann surface `X`. Then
  `p ∘ ψ`, for a round model `ψ` of `Ω` (Li–Zhong, Theorem 2.1), is a `ConfAnnulus X` of modulus
  `confMod Ω` (Theorem 2.2).
-/

open Set Metric Topology TauCeti LiZhongQC
open scoped Manifold

noncomputable section

namespace Thurston

variable {C₁ C₂ : Set ℂ}

/-- **The complementary components of a ring region are not points.** -/
theorem ringRegion_nondegenerate (h₁ : IsJordanCurve C₁) (h₂ : IsJordanCurve C₂)
    (hin : C₂ ⊆ filledHull C₁ \ C₁) :
    ∀ x ∈ (toExt (ringRegion C₁ C₂))ᶜ,
      connectedComponentIn (toExt (ringRegion C₁ C₂))ᶜ x ≠ {x} := by
  obtain ⟨hc, hPc, hQc, hPp, hQp, hPQ⟩ := ringRegion_pieces h₁ h₂ hin
  have hcomp := fun {x} (hx : x ∈ toExt (filledHull C₂)) =>
    connectedComponentIn_eq_of_closed_cover hc hPc hQc hPQ hPp hx
  have hcomp' := fun {x} (hx : x ∈ closure (toExt (filledHull C₁)ᶜ)) =>
    connectedComponentIn_eq_of_closed_cover (hc.trans (union_comm _ _)) hQc hPc hPQ.symm hQp hx
  intro x hx
  rw [hc] at hx
  rcases hx with hx | hx
  · rw [hcomp hx]
    intro h
    -- `filledHull C₂` has two distinct points
    have hns := h₂.not_subsingleton
    apply hns
    intro a ha b hb
    have hA : (a : OnePoint ℂ) ∈ ({x} : Set (OnePoint ℂ)) := h ▸ ⟨a, subset_filledHull ha, rfl⟩
    have hB : (b : OnePoint ℂ) ∈ ({x} : Set (OnePoint ℂ)) := h ▸ ⟨b, subset_filledHull hb, rfl⟩
    exact OnePoint.coe_injective (hA.trans hB.symm)
  · rw [hcomp' hx]
    intro h
    -- the closure of the outside contains `∞` and a finite point
    obtain ⟨w, hw⟩ := nonempty_compl_filledHull (E := ℂ) h₁.isCompact.isBounded
    have hw' : (w : OnePoint ℂ) ∈ closure (toExt (filledHull C₁)ᶜ) := subset_closure ⟨w, hw, rfl⟩
    have hinf := infty_mem_closure_toExt_compl h₁
    rw [h] at hw' hinf
    exact OnePoint.coe_ne_infty w (hw'.trans hinf.symm)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- **A ring region mapped injectively and holomorphically is a conformal annulus.** -/
theorem exists_confAnnulus_of_injOn {Ω : Set ℂ} (hΩ : IsDoublyConnected Ω)
    (hnd : ∀ x ∈ (toExt Ω)ᶜ, connectedComponentIn (toExt Ω)ᶜ x ≠ {x}) {p : ℂ → X}
    (hp : ∀ w ∈ Ω, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) p w) (hpinj : InjOn p Ω) :
    ∃ C : ConfAnnulus X, C.mod = confMod Ω ∧ ∃ ψ : ℂ → ℂ,
      IsConformalOnto ψ (annulus C.r₁ C.r₂) Ω ∧ ∀ z, C.e z = p (ψ z) := by
  obtain ⟨r₁, r₂, h₁, h₁₂, heq⟩ := thm2_1_canonical_form_annulus hΩ hnd
  obtain ⟨ψ, hψ⟩ := heq.symm hΩ.1
  have hAo : IsOpen (annulus r₁ r₂) := isOpen_annulus r₁ r₂
  have hψd : ∀ z ∈ annulus r₁ r₂, DifferentiableAt ℂ ψ z := fun z hz =>
    hψ.1.differentiableAt (hAo.mem_nhds hz)
  have hψΩ : ∀ z ∈ annulus r₁ r₂, ψ z ∈ Ω := fun z hz => hψ.2.2 ▸ mem_image_of_mem ψ hz
  let C : ConfAnnulus X :=
    { r₁ := r₁
      r₂ := r₂
      pos := h₁
      lt := h₁₂
      e := fun z => p (ψ z)
      inj := fun z hz z' hz' h => hψ.2.1 hz hz' (hpinj (hψΩ z hz) (hψΩ z' hz') h)
      holo := fun z hz => (hp _ (hψΩ z hz)).comp z (hψd z hz).mdifferentiableAt }
  refine ⟨C, ?_, ψ, hψ, fun z => rfl⟩
  show confMod (annulus r₁ r₂) = confMod Ω
  unfold confMod
  rw [thm2_2_dcModulus_conformal_invariant hΩ heq]

end Thurston
