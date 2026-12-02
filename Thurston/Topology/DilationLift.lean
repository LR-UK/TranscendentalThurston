module

public import Thurston.Topology.Parabolic
public import Thurston.Topology.CayleyAxisTransport
public import Thurston.Topology.HyperbolicLiftEndpoints

@[expose] public section

/-! # A periodic lift and its chosen Cayley coordinates -/

open Set Function Metric Complex Topology unitInterval

noncomputable section
namespace Thurston

/-- Data of a periodic lift of a closed curve whose deck action
is a nontrivial positive dilation in Cayley coordinates. -/
structure DilationLift {X : Type*} [TopologicalSpace X] {A : Set X}
    (p : ℂ → X) (γ : C(Circle, (Aᶜ : Set X))) where
  lift : C(ℝ, ball (0 : ℂ) 1)
  projects : ∀ s, p (lift s) = γ (Circle.exp (2 * Real.pi * s))
  deck : ℂ → ℂ
  automorphism : IsDiskAutPlus deck
  deck_projects : ∀ z, ‖z‖ < 1 → p (deck z) = p z
  step : ∀ s, (lift (s + 1) : ℂ) = deck (lift s)
  upper : ℂ
  upper_norm : ‖upper‖ = 1
  centre : ℝ
  multiplier : ℝ
  multiplier_pos : 0 < multiplier
  multiplier_ne_one : multiplier ≠ 1
  change_coordinate : ∀ z, ‖z‖ < 1 →
    cayleyAt upper (deck z) - centre = multiplier * (cayleyAt upper z - centre)

namespace DilationLift

variable {X : Type*} [TopologicalSpace X] {A : Set X} {p : ℂ → X}
  {γ : C(Circle, (Aᶜ : Set X))}

/-- The finite boundary point of the Cayley axis. -/
def lower (L : DilationLift p γ) : ℂ := cayleyLow L.upper L.centre

theorem lower_norm (L : DilationLift p γ) : ‖L.lower‖ = 1 :=
  norm_cayleyLow L.upper_norm L.centre

theorem lower_ne_upper (L : DilationLift p γ) : L.lower ≠ L.upper :=
  cayleyLow_ne L.upper_norm L.centre

theorem deck_fixes_ends (L : DilationLift p γ) : L.deck L.lower = L.lower ∧ L.deck L.upper = L.upper :=
  fixed_endpoints_of_dilation_lift L.automorphism L.step L.upper_norm
    L.multiplier_pos L.multiplier_ne_one L.change_coordinate

theorem exists_path_with_ends (L : DilationLift p γ) :
    ∃ q : Path L.lower L.upper,
      ∀ t : I, t ≠ 0 → t ≠ 1 → ∃ s : ℝ, q t = (L.lift s : ℂ) := by
  apply exists_path_of_dilation_lift L.lift L.upper_norm L.multiplier_pos L.multiplier_ne_one
  · exact fun s => cayleyAt_sub_im_pos L.upper_norm (mem_ball_zero_iff.1 (L.lift s).2) L.centre
  · intro s
    rw [L.step]
    exact L.change_coordinate _ (mem_ball_zero_iff.1 (L.lift s).2)

/-- Rebase a periodic lift by a deck transformation and transport its
Cayley coordinates and endpoints at the same time. -/
theorem exists_translated (L : DilationLift p γ) {h : ℂ → ℂ} (hh : IsDiskAutPlus h)
    (hp : ∀ z, ‖z‖ < 1 → p (h z) = p z) :
    ∃ L' : DilationLift p γ, (∀ t, (L'.lift t : ℂ) = h (L.lift t)) ∧
      L'.upper = h L.upper ∧ L'.lower = h L.lower ∧
      ∀ z, ‖z‖ < 1 → (cayleyAt L.upper z).re = L.centre →
        (cayleyAt L'.upper (h z)).re = L'.centre := by
  obtain ⟨i, hi, hleft, hright⟩ := isDiskAutPlus_inv h hh
  obtain ⟨hu, y, k, -, hLow, hCoord⟩ := exists_cayleyAxisTransport hh L.upper_norm L.centre
  obtain ⟨H, hH, hHcomp⟩ := isDiskAutPlus_comp L.automorphism hi
  obtain ⟨K, hK, hKcomp⟩ := isDiskAutPlus_comp hh hH
  have hKeq (z : ℂ) (hz : ‖z‖ ≤ 1) : K z = h (L.deck (i z)) :=
    (hKcomp z hz).symm.trans (congrArg h (hHcomp z hz).symm)
  let Γ : C(ℝ, ball (0 : ℂ) 1) := (diskAutHomeomorph hh : C(_, _)).comp L.lift
  have hΓ (t : ℝ) : (Γ t : ℂ) = h (L.lift t) := rfl
  have hiD (z : ℂ) (hz : ‖z‖ < 1) : ‖i z‖ < 1 := isDiskAutPlus_mapsTo_disk i hi z hz
  have hGD (z : ℂ) (hz : ‖z‖ < 1) : ‖L.deck z‖ < 1 :=
    isDiskAutPlus_mapsTo_disk L.deck L.automorphism z hz
  have hKp (z : ℂ) (hz : ‖z‖ < 1) : p (K z) = p z := by
    rw [hKeq z hz.le, hp _ (hGD _ (hiD _ hz)), L.deck_projects _ (hiD _ hz)]
    exact (hp _ (hiD _ hz)).symm.trans (congrArg p (hright z hz.le))
  have hStep (t : ℝ) : (Γ (t + 1) : ℂ) = K (Γ t) := by
    rw [hKeq _ (mem_ball_zero_iff.1 (Γ t).2).le, hΓ, hΓ, L.step]
    rw [hleft _ (mem_ball_zero_iff.1 (L.lift t).2).le]
  have hKchart (z : ℂ) (hz : ‖z‖ < 1) :
      cayleyAt (h L.upper) (K z) - y = L.multiplier * (cayleyAt (h L.upper) z - y) := by
    have ht := hCoord (i z) (hiD _ hz)
    rw [hright z hz.le] at ht
    rw [hKeq z hz.le, hCoord _ (hGD _ (hiD _ hz)), L.change_coordinate _ (hiD _ hz), ht]
    ring
  let L' : DilationLift p γ :=
    { lift := Γ
      projects := fun t => by rw [hΓ, hp _ (mem_ball_zero_iff.1 (L.lift t).2), L.projects]
      deck := K
      automorphism := hK
      deck_projects := hKp
      step := hStep
      upper := h L.upper
      upper_norm := hu
      centre := y
      multiplier := L.multiplier
      multiplier_pos := L.multiplier_pos
      multiplier_ne_one := L.multiplier_ne_one
      change_coordinate := hKchart }
  refine ⟨L', hΓ, rfl, hLow.symm, ?_⟩
  intro z hz hline
  have he := congrArg Complex.re (hCoord z hz)
  simp only [sub_re, ofReal_re, mul_re, ofReal_im, mul_zero, zero_mul, sub_zero, hline, sub_self] at he
  exact sub_eq_zero.1 he

/-- All freely homotopic representatives lift with these ordered endpoints. -/
theorem exists_lift_with_ends [ChartedSpace ℂ X] (L : DilationLift p γ)
    (hp : MS.IsHoloDiscCover A p) (β : C(Circle, (Aᶜ : Set X))) (hβ : γ.Homotopic β) :
    ∃ Δ : C(ℝ, ball (0 : ℂ) 1),
      (∀ s, p (Δ s) = β (Circle.exp (2 * Real.pi * s))) ∧
      ∃ q : Path L.lower L.upper, ∀ t : I, t ≠ 0 → t ≠ 1 → ∃ s : ℝ, q t = (Δ s : ℂ) :=
  hp.exists_lift_with_dilation_ends γ β hβ L.lift L.projects L.automorphism L.deck_projects
    L.step L.upper_norm L.multiplier_pos L.multiplier_ne_one L.change_coordinate

end DilationLift

/-- Choose a periodic dilation lift at a given point over an essential
nonperipheral loop. -/
theorem MS.IsHoloDiscCover.nonempty_dilationLift
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X] [CompactSpace X]
    {A : Set X} (hA : A.Finite) {p : ℂ → X} (hp : MS.IsHoloDiscCover A p)
    (γ : C(Circle, (Aᶜ : Set X))) (hess : IsEssentialLoop γ)
    (hnp : ¬ ∃ a ∈ A, ∀ U ∈ 𝓝 a, ∃ γ' : C(Circle, (Aᶜ : Set X)),
      γ'.Homotopic γ ∧ ∀ θ, (γ' θ : X) ∈ U)
    (w₀ : ball (0 : ℂ) 1) (hw₀ : p w₀ = γ 1) :
    Nonempty (DilationLift p γ) := by
  obtain ⟨Γ, -, hΓ, G, hG, hGP, hGS, ζ, hζ, x, k, hk, hk₁, hchart⟩ :=
    hp.exists_dilation_normal_form hA γ hess hnp w₀ hw₀
  exact ⟨⟨Γ, hΓ, G, hG, hGP, hGS, ζ, hζ, x, k, hk, hk₁, hchart⟩⟩

end Thurston

