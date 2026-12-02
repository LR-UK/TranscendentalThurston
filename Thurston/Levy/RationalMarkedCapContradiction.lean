module

public import Thurston.Levy.MarkedCapInverse
public import Thurston.Levy.RationalPoleCaps

@[expose] public section

/-! # The finite-degree cap contradiction for actual marked iterates -/

open Set Function Metric Topology TauCeti
noncomputable section
namespace Thurston

/-- The target of an inverse cap is a centred closed Jordan disc with
an enlarged chart that meets the marking only at the centre. -/
structure CentredMarkedCap {S : Type*} [TopologicalSpace S] (A : Finset S) where
  chart : OpenPartialHomeomorph S ℂ
  radius : ℝ
  one_lt_radius : 1 < radius
  ball_subset_target : ball (0 : ℂ) radius ⊆ chart.target
  marked_subset_centre : chart.symm '' (ball (0 : ℂ) radius \ {0}) ⊆ (A : Set S)ᶜ

namespace CentredMarkedCap
variable {S : Type*} [TopologicalSpace S] {A : Finset S}

/-- The open disc inside the chosen cap boundary. -/
def disc (D : CentredMarkedCap A) : Set S := D.chart.symm '' ball (0 : ℂ) 1

/-- The inverse cap inside the lift of the chosen cap boundary. -/
def inverseDisc (D : CentredMarkedCap A) (g : C(↥(ball (0 : ℂ) D.radius), S)) : Set S :=
  g '' {z | (z : ℂ) ∈ ball (0 : ℂ) 1}

theorem centre_eq_of_mem_disc_and_marks (D : CentredMarkedCap A)
    {a : S} (ha : a ∈ D.disc) (haA : a ∈ A) : a = D.chart.symm 0 := by
  obtain ⟨z, hz, rfl⟩ := ha
  by_cases h : z = 0
  · rw [h]
  · exfalso
    exact D.marked_subset_centre ⟨z, ⟨ball_subset_ball D.one_lt_radius.le hz, h⟩, rfl⟩ haA

end CentredMarkedCap

/-- If the four-pole caps at the intermediate level are all one-mark
discs, the actual unramified inverse discs give the contradiction.
The turning identities refer to the original cap and its actual
inverse boundary, so they can be obtained from the placed limiting
differentials without assuming the existence of an inverse disc. -/
theorem false_of_four_simple_pole_marked_caps
    {S I : Type*} [TopologicalSpace S]
    {f : S → S} (hf : Continuous f) (e : S → ℕ)
    (hlocal : ∀ x, IsLocalPowerAt f x (e x))
    (A : Finset S) (hforward : MapsTo f (A : Set S) (A : Set S)) {m : ℕ}
    (hCov : IsCoveringMapOn (f^[m]) ((A : Set S)ᶜ))
    (hFin : ∀ y, ((f^[m]) ⁻¹' {y}).Finite)
    (hFour : ∀ B : Finset S, B ⊆ A → B.card = 4 →
      ∃ a ∈ B, ∃ x : S, x ∉ A ∧ f^[m] x = a ∧ UnramifiedAlong f e m x)
    (P : Finset I) (hP : 4 ≤ P.card)
    (D : I → CentredMarkedCap A)
    (hDisjoint : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → Disjoint (D i).disc (D j).disc)
    (V : I → Finset S) (ord ord' : S → ℤ)
    (hV : ∀ i ∈ P, (V i : Set S) ⊆ (D i).disc)
    (hMark : ∀ i ∈ P, ∀ x ∈ V i, ord x < 0 → x ∈ A)
    (hTurn : ∀ i ∈ P, (1 : ℤ) = 2 + ∑ x ∈ V i, ord x)
    (hUpperTurn : ∀ i ∈ P, ∀ x : S, ∀ g : C(↥(ball (0 : ℂ) (D i).radius), S),
      (∀ z, f^[m] (g z) = (D i).chart.symm z) →
      g ⟨0, mem_ball_self (zero_lt_one.trans (D i).one_lt_radius)⟩ = x →
      ∃ V' : Finset S, (V' : Set S) ⊆ (D i).inverseDisc g ∧
        (∀ y ∈ V', ord' y < 0 → y ∈ A) ∧ (1 : ℤ) = 2 + ∑ y ∈ V', ord' y) : False := by
  classical
  have hSingle (i : I) (_hi : i ∈ P) (x : S) (hx : x ∈ (D i).disc)
      (y : S) (hy : y ∈ (D i).disc) (hxA : x ∈ A) (hyA : y ∈ A) : x = y :=
    ((D i).centre_eq_of_mem_disc_and_marks hx hxA).trans
      ((D i).centre_eq_of_mem_disc_and_marks hy hyA).symm
  refine false_of_four_simple_pole_discs_and_every_unramified_pullback f e A hforward
    hFour P hP (fun i => (D i).disc) V ord ord' hV hSingle hDisjoint hMark hTurn ?_
  intro i hi a ha haA x hxa hUnramified
  let C := D i
  have hR : 0 < C.radius := zero_lt_one.trans C.one_lt_radius
  have hCenter := C.centre_eq_of_mem_disc_and_marks ha haA
  obtain ⟨g, hg, -, hg₀⟩ := exists_marked_cap_inverse_of_unramifiedAlong hf e hlocal _ hCov
    hFin C.chart hR C.ball_subset_target C.marked_subset_centre (hxa.trans hCenter) hUnramified
  obtain ⟨V', hV', hMark', hTurn'⟩ := hUpperTurn i hi x g hg hg₀
  refine ⟨C.inverseDisc g, V', ⟨⟨0, mem_ball_self hR⟩, mem_ball_self one_pos, hg₀⟩,
    hV', ?_, ?_, hMark', hTurn'⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, hz, (hg z).symm⟩
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ he
    apply congrArg g
    apply Subtype.ext
    apply C.chart.symm.injOn (C.ball_subset_target z.2) (C.ball_subset_target w.2)
    rwa [← hg z, ← hg w]

end Thurston