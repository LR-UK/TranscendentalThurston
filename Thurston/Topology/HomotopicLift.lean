module

public import Thurston.Topology.PeriodicLift

@[expose] public section

/-! # Freely homotopic loops share their deck element

Let `π` be a holomorphic disc cover of `X ∖ A`, and `γ`, `β` freely homotopic loops in `X ∖ A`.
Suppose `Γ` is a periodic lift of `γ` with deck element `G`, that is `Γ(s+1) = G(Γ s)`.

**Theorem** (`IsHoloDiscCover.exists_periodic_lift_of_homotopic`). `β` has a periodic lift
`Γ_β` with the same deck element: `Γ_β(s+1) = G(Γ_β s)`.

**Proof.** Lift the homotopy `(u, s) ↦ F(u, e^{2πis})` through the covering over `X ∖ A`, starting
from `Γ` (Mathlib `IsCoveringMap.liftHomotopy`). Its end is `Γ_β`. The maps `(u, s) ↦ H̃(u, s+1)`
and `(u, s) ↦ G(H̃(u, s))` both lift the same homotopy and both start at `s ↦ Γ(s+1) = G(Γ s)`.
They coincide by uniqueness of homotopy lifts (`eq_liftHomotopy_iff'`).

This puts the two homotopic curves of the band into the same annular cover (band route A).
-/

open Set Metric Complex Topology TauCeti

noncomputable section

namespace Thurston.MS.IsHoloDiscCover

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {A : Set X} {π : ℂ → X}

/-- Freely homotopic loops have periodic lifts with the same continuous deck map. -/
theorem exists_periodic_lift_of_homotopic_continuousDeck (hπ : IsHoloDiscCover A π)
    (γ β : C(Circle, (Aᶜ : Set X))) (hγβ : γ.Homotopic β)
    (Γ : C(ℝ, ball (0 : ℂ) 1)) (hΓ : ∀ s, π (Γ s) = γ (Circle.exp (2 * Real.pi * s)))
    (g : C(ball (0 : ℂ) 1, ball (0 : ℂ) 1)) (hgπ : ∀ z, π (g z) = π z)
    (hGΓ : ∀ s, Γ (s + 1) = g (Γ s)) :
    ∃ Γβ : C(ℝ, ball (0 : ℂ) 1), (∀ s, π (Γβ s) = β (Circle.exp (2 * Real.pi * s))) ∧
      ∀ s, Γβ (s + 1) = g (Γβ s) := by
  obtain ⟨F⟩ := hγβ
  have cov := hπ.isCoveringMapOn.isCoveringMap_restrictPreimage
  have hgE : ∀ z : ((fun w : ball (0 : ℂ) 1 => π w) ⁻¹' Aᶜ), π (g z) ∈ Aᶜ := fun z => by rw [hgπ]; exact z.2
  have hΓE : ∀ s, π (Γ s) ∈ Aᶜ := fun s => by rw [hΓ]; exact (γ _).2
  let Γ' : C(ℝ, ((fun w : ball (0 : ℂ) 1 => π w) ⁻¹' Aᶜ)) := ⟨fun s => ⟨Γ s, hΓE s⟩, by fun_prop⟩
  let H : C(unitInterval × ℝ, (Aᶜ : Set X)) :=
    ⟨fun p => F (p.1, Circle.exp (2 * Real.pi * p.2)), by fun_prop⟩
  have H_0 : ∀ s, H (0, s) = Aᶜ.restrictPreimage (fun w : ball (0 : ℂ) 1 => π w) (Γ' s) := fun s => by
    apply Subtype.ext
    show (F (0, Circle.exp (2 * Real.pi * s)) : X) = π (Γ s)
    rw [F.apply_zero, hΓ]
  set Ht := cov.liftHomotopy H Γ' H_0 with hHt
  have hHt_lifts : ∀ q, π ((Ht q : ball (0 : ℂ) 1)) = H q := fun q =>
    congrArg Subtype.val (congrFun (cov.liftHomotopy_lifts H Γ' H_0) q)
  have hHper : ∀ (u : unitInterval) (s : ℝ), H (u, s + 1) = H (u, s) := fun u s => by
    show F (u, Circle.exp (2 * Real.pi * (s + 1))) = F (u, Circle.exp (2 * Real.pi * s))
    rw [mul_add, mul_one, Circle.exp_add_two_pi]
  -- the shifted lift and the deck-translated lift
  let Γ'' : C(ℝ, ((fun w : ball (0 : ℂ) 1 => π w) ⁻¹' Aᶜ)) := ⟨fun s => ⟨Γ (s + 1), show π (Γ (s + 1) : ℂ) ∈ Aᶜ by rw [hΓ]; exact (γ _).2⟩, by fun_prop⟩
  have H_0' : ∀ s, H (0, s) = Aᶜ.restrictPreimage (fun w : ball (0 : ℂ) 1 => π w) (Γ'' s) := fun s => by
    rw [← hHper, H_0]; rfl
  let H₁ : C(unitInterval × ℝ, ((fun w : ball (0 : ℂ) 1 => π w) ⁻¹' Aᶜ)) := ⟨fun q => Ht (q.1, q.2 + 1), by fun_prop⟩
  let H₂ : C(unitInterval × ℝ, ((fun w : ball (0 : ℂ) 1 => π w) ⁻¹' Aᶜ)) := ⟨fun q => ⟨g (Ht q), hgE (Ht q)⟩, by fun_prop⟩
  have e₁ : H₁ = cov.liftHomotopy H Γ'' H_0' := by
    rw [cov.eq_liftHomotopy_iff']
    refine ⟨funext fun q => Subtype.ext ?_, fun s => ?_⟩
    · show π ((Ht (q.1, q.2 + 1) : ball (0 : ℂ) 1)) = H q
      rw [hHt_lifts, hHper]
    · show Ht (0, s + 1) = Γ'' s
      rw [hHt, cov.liftHomotopy_zero]; rfl
  have e₂ : H₂ = cov.liftHomotopy H Γ'' H_0' := by
    rw [cov.eq_liftHomotopy_iff']
    refine ⟨funext fun q => Subtype.ext ?_, fun s => ?_⟩
    · show π (g (Ht q)) = H q
      rw [hgπ, hHt_lifts]
    · apply Subtype.ext
      show g (Ht (0, s) : ball (0 : ℂ) 1) = Γ (s + 1)
      rw [hHt, cov.liftHomotopy_zero, hGΓ]
      rfl
  refine ⟨⟨fun s => (Ht (1, s) : ball (0 : ℂ) 1), by fun_prop⟩, fun s => ?_, fun s => ?_⟩
  · show π ((Ht (1, s) : ball (0 : ℂ) 1)) = _
    rw [hHt_lifts]
    show (F (1, _) : X) = _
    rw [F.apply_one]
  · exact congrArg (fun K : C(unitInterval × ℝ, ((fun w : ball (0 : ℂ) 1 => π w) ⁻¹' Aᶜ)) =>
      (K (1, s) : ball (0 : ℂ) 1)) (e₁.trans e₂.symm)

/-- Freely homotopic loops have periodic lifts with the same holomorphic deck element. -/
theorem exists_periodic_lift_of_homotopic (hπ : IsHoloDiscCover A π)
    (γ β : C(Circle, (Aᶜ : Set X))) (hγβ : γ.Homotopic β)
    (Γ : C(ℝ, ball (0 : ℂ) 1)) (hΓ : ∀ s, π (Γ s) = γ (Circle.exp (2 * Real.pi * s)))
    {G : ℂ → ℂ} (hG : IsDiskAutPlus G) (hGπ : ∀ z : ℂ, ‖z‖ < 1 → π (G z) = π z)
    (hGΓ : ∀ s, (Γ (s + 1) : ℂ) = G (Γ s)) :
    ∃ Γβ : C(ℝ, ball (0 : ℂ) 1), (∀ s, π (Γβ s) = β (Circle.exp (2 * Real.pi * s))) ∧
      ∀ s, (Γβ (s + 1) : ℂ) = G (Γβ s) := by
  let g : C(ball (0 : ℂ) 1, ball (0 : ℂ) 1) := diskAutHomeomorph hG
  obtain ⟨Γβ, hΓβ, hstep⟩ := hπ.exists_periodic_lift_of_homotopic_continuousDeck γ β hγβ Γ hΓ g
    (fun z => hGπ z (mem_ball_zero_iff.1 z.2)) (fun s => Subtype.ext (hGΓ s))
  exact ⟨Γβ, hΓβ, fun s => congrArg Subtype.val (hstep s)⟩

end Thurston.MS.IsHoloDiscCover
