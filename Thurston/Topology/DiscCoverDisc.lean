module

public import Thurston.Topology.JordanDisc
public import Thurston.MS.HoloDiscCover
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

@[expose] public section

/-! # Lifted Jordan discs in the holomorphic disc cover (Epstein, Lemma 1.6, for `X ∖ A`)

Let `π` be a holomorphic disc cover of `X ∖ A` (`IsHoloDiscCover A π`). The deck transformations
are disc automorphisms (`IsHoloDiscCover.exists_deck`). They act on the open unit disc `ball 0 1`
transitively on fibres and freely (`eqOn_of_lift`: a deck map fixing a point agrees with the
identity).

**Theorem** (`IsHoloDiscCover.injOn_lifted_disc`). Let `C̃ ⊆ 𝔻` be a closed lift of a simple
closed curve: `π` is injective on `C̃`, and `C̃` is a Jordan curve after identifying `𝔻` with `ℂ`
(`Homeomorph.unitBall`). Then `π` is injective on the lifted Jordan disc. This is the step of
Epstein's Theorem 1.7, "a null-homotopic simple closed curve bounds an embedded disc", that uses
the planar Schoenflies theorem.
-/

open Set Metric Complex

noncomputable section

namespace Thurston

open TauCeti

/-- A disc automorphism as a homeomorphism of the open unit disc. -/
def diskAutHomeomorph {γ : ℂ → ℂ} (hγ : IsDiskAutPlus γ) : ball (0 : ℂ) 1 ≃ₜ ball (0 : ℂ) 1 :=
  let hinv := isDiskAutPlus_inv γ hγ
  let γ' := hinv.choose
  have hγ' : IsDiskAutPlus γ' := hinv.choose_spec.1
  { toFun := fun z => ⟨γ z, mem_ball_zero_iff.2
      (isDiskAutPlus_mapsTo_disk γ hγ z (mem_ball_zero_iff.1 z.2))⟩
    invFun := fun z => ⟨γ' z, mem_ball_zero_iff.2
      (isDiskAutPlus_mapsTo_disk γ' hγ' z (mem_ball_zero_iff.1 z.2))⟩
    left_inv := fun z => Subtype.ext (hinv.choose_spec.2.1 z (mem_ball_zero_iff.1 z.2).le)
    right_inv := fun z => Subtype.ext (hinv.choose_spec.2.2 z (mem_ball_zero_iff.1 z.2).le)
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      exact continuousOn_iff_continuous_restrict.1 (fun z hz =>
        (isDiskAutPlus_differentiableAt γ hγ z (mem_ball_zero_iff.1 hz)).continuousAt
          |>.continuousWithinAt)
    continuous_invFun := by
      refine Continuous.subtype_mk ?_ _
      exact continuousOn_iff_continuous_restrict.1 (fun z hz =>
        (isDiskAutPlus_differentiableAt γ' hγ' z (mem_ball_zero_iff.1 hz)).continuousAt
          |>.continuousWithinAt) }

@[simp] theorem diskAutHomeomorph_apply {γ : ℂ → ℂ} (hγ : IsDiskAutPlus γ)
    (z : ball (0 : ℂ) 1) : (diskAutHomeomorph hγ z : ℂ) = γ z := rfl

namespace MS.IsHoloDiscCover

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {A : Set X} {π : ℂ → X}
  (hπ : MS.IsHoloDiscCover A π)
include hπ

/-- Deck transformations act transitively on fibres. -/
theorem deck_homeomorph (x y : ball (0 : ℂ) 1) (hxy : π x = π y) :
    ∃ g : ball (0 : ℂ) 1 ≃ₜ ball (0 : ℂ) 1, (∀ z : ball (0 : ℂ) 1, π (g z) = π z) ∧ g x = y := by
  obtain ⟨γ, hγ, hγx, hγπ⟩ := hπ.exists_deck (mem_ball_zero_iff.1 x.2)
    (mem_ball_zero_iff.1 y.2) hxy
  exact ⟨diskAutHomeomorph hγ, fun z => hγπ z (mem_ball_zero_iff.1 z.2),
    Subtype.ext hγx⟩

/-- Deck transformations act freely: a deck map with a fixed point is the identity. -/
theorem deck_free (g : ball (0 : ℂ) 1 ≃ₜ ball (0 : ℂ) 1)
    (hg : ∀ z : ball (0 : ℂ) 1, π (g z) = π z) (z₀ : ball (0 : ℂ) 1) (hz₀ : g z₀ = z₀)
    (w : ball (0 : ℂ) 1) : g w = w := by
  classical
  set G : ℂ → ℂ := fun z => if h : z ∈ ball (0 : ℂ) 1 then (g ⟨z, h⟩ : ℂ) else 0 with hG
  have hGc : ContinuousOn G (ball (0 : ℂ) 1) := by
    rw [continuousOn_iff_continuous_restrict]
    convert continuous_subtype_val.comp g.continuous using 1
    ext z
    show (if h : (z : ℂ) ∈ ball (0 : ℂ) 1 then (g ⟨z, h⟩ : ℂ) else 0) = (g z : ℂ)
    rw [dif_pos z.2]
  have hGeq : ∀ z (h : z ∈ ball (0 : ℂ) 1), G z = g ⟨z, h⟩ := fun z h => by
    show (if h' : z ∈ ball (0 : ℂ) 1 then (g ⟨z, h'⟩ : ℂ) else 0) = _
    rw [dif_pos h]
  have heq := hπ.eqOn_of_lift isOpen_ball (convex_ball 0 1) hGc continuousOn_id
    (fun z hz => by rw [hGeq z hz]; exact mem_ball_zero_iff.1 (g ⟨z, hz⟩).2)
    (fun z hz => mem_ball_zero_iff.1 hz)
    (fun z hz => by rw [hGeq z hz, hg ⟨z, hz⟩]; rfl) z₀.2
    (by rw [hGeq z₀ z₀.2]; simp [hz₀])
  apply Subtype.ext
  have := heq w.2
  rw [hGeq w w.2] at this
  simpa using this

/-- **Lemma 1.6 for the disc cover.** -/
theorem injOn_lifted_disc {Ct : Set (ball (0 : ℂ) 1)}
    (hJ : IsJordanCurve (Homeomorph.unitBall.symm '' Ct))
    (hinj : InjOn (fun z : ball (0 : ℂ) 1 => π z) Ct) :
    InjOn (fun z : ball (0 : ℂ) 1 => π z)
      (Homeomorph.unitBall.symm ⁻¹' filledHull (Homeomorph.unitBall.symm '' Ct)) :=
  Thurston.injOn_lifted_disc (fun z : ball (0 : ℂ) 1 => π z) Homeomorph.unitBall.symm
    (fun x y h => hπ.deck_homeomorph x y h) (fun g hg z hz w => hπ.deck_free g hg z hz w) hJ hinj

end MS.IsHoloDiscCover

end Thurston
