module

public import Thurston.Topology.DeckBoundary
public import Thurston.Topology.HomotopicLift
public import Thurston.Topology.PathFromEnds
public import Thurston.Topology.PeriodicLiftEndpoints

@[expose] public section

/-! # The boundary ends of a hyperbolic periodic lift -/

open Set Filter Function Topology Metric Complex unitInterval

namespace Thurston

/-- A lift equivariant under an expanding dilation leads from its
lower boundary fixed point to its upper one, with all interior points
of the path still in the original lift. -/
theorem exists_path_of_expanding_dilation_lift
    (Γ : C(ℝ, ↥(ball (0 : ℂ) 1))) {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    {x k : ℝ} (hk : 1 < k)
    (him : ∀ s, 0 < (cayleyAt ζ (Γ s) - x).im)
    (hper : ∀ s, cayleyAt ζ (Γ (s + 1)) - x = k * (cayleyAt ζ (Γ s) - x)) :
    ∃ p : Path (cayleyLow ζ x) ζ, ∀ t : I, t ≠ 0 → t ≠ 1 → ∃ s : ℝ, p t = (Γ s : ℂ) := by
  let w (s : ℝ) : ℂ := cayleyAt ζ (Γ s) - x
  have hw : Continuous w := (continuous_cayleyAt_disc hζ Γ).sub continuous_const
  have hne (s : ℝ) : w s ≠ 0 := by
    intro h
    have hi := him s
    change 0 < (w s).im at hi
    rw [h, Complex.zero_im] at hi
    exact lt_irrefl _ hi
  have hwper (s : ℝ) : w (s + 1) = k • w s := by
    change w (s + 1) = (k : ℂ) * w s
    exact hper s
  obtain ⟨hbot, htop⟩ := tendsto_dilation_equivariant_curve hk hw hne hwper
  have he (s : ℝ) : cayleyInv ζ x (w s) = (Γ s : ℂ) :=
    cayleyInv_cayleyAt hζ (mem_ball_zero_iff.1 (Γ s).2)
  let F : C(ℝ, ℂ) := ⟨fun s => Γ s, continuous_subtype_val.comp Γ.continuous⟩
  have h₀ : Tendsto F atBot (𝓝 (cayleyLow ζ x)) := by
    apply tendsto_of_seq_tendsto
    intro u hu
    exact (tendsto_cayleyInv_zero (ζ := ζ) (x := x) (hbot.comp hu)).congr
      (fun n => he (u n))
  have h₁ : Tendsto F atTop (𝓝 ζ) := by
    apply tendsto_of_seq_tendsto
    intro u hu
    exact (tendsto_cayleyInv_of_norm_tendsto (x := x) hζ (htop.comp hu)).congr
      (fun n => he (u n))
  obtain ⟨p, hp⟩ := exists_path_of_tendsto_both_ends F h₀ h₁
  refine ⟨p, fun t ht₀ ht₁ => ?_⟩
  obtain ⟨s, hs⟩ := hp t ht₀ ht₁
  exact ⟨s, hs.symm⟩

/-- The same path through a hyperbolic lift is available for a
contracting dilation by reversing the real parameter. -/
theorem exists_path_of_dilation_lift
    (Γ : C(ℝ, ↥(ball (0 : ℂ) 1))) {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    {x k : ℝ} (hk : 0 < k) (hk₁ : k ≠ 1)
    (him : ∀ s, 0 < (cayleyAt ζ (Γ s) - x).im)
    (hper : ∀ s, cayleyAt ζ (Γ (s + 1)) - x = k * (cayleyAt ζ (Γ s) - x)) :
    ∃ p : Path (cayleyLow ζ x) ζ, ∀ t : I, t ≠ 0 → t ≠ 1 → ∃ s : ℝ, p t = (Γ s : ℂ) := by
  by_cases hgt : 1 < k
  · exact exists_path_of_expanding_dilation_lift Γ hζ hgt him hper
  have hlt : k < 1 := lt_of_le_of_ne (le_of_not_gt hgt) hk₁
  let Γ' : C(ℝ, ↥(ball (0 : ℂ) 1)) := Γ.comp ⟨Neg.neg, continuous_neg⟩
  have hper' (s : ℝ) : cayleyAt ζ (Γ' (s + 1)) - x =
      ((k⁻¹ : ℝ) : ℂ) * (cayleyAt ζ (Γ' s) - x) := by
    have hh := hper (-(s + 1))
    rw [show -(s + 1) + 1 = -s by ring] at hh
    change cayleyAt ζ (Γ (-(s + 1))) - x =
      ((k⁻¹ : ℝ) : ℂ) * (cayleyAt ζ (Γ (-s)) - x)
    rw [hh, ← mul_assoc, Complex.ofReal_inv, inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hk.ne'), one_mul]
  obtain ⟨p, hp⟩ := exists_path_of_expanding_dilation_lift Γ' hζ
    ((one_lt_inv₀ hk).2 hlt) (fun s => him (-s)) hper'
  refine ⟨p, fun t ht₀ ht₁ => ?_⟩
  obtain ⟨s, hs⟩ := hp t ht₀ ht₁
  exact ⟨-s, hs⟩

namespace MS.IsHoloDiscCover

/-- A freely homotopic loop has a lift joining the prescribed ideal
endpoints of a chosen dilation lift. -/
theorem exists_lift_with_dilation_ends
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {A : Set X} {p : ℂ → X}
    (hp : IsHoloDiscCover A p)
    (γ β : C(Circle, (Aᶜ : Set X))) (hγβ : γ.Homotopic β)
    (Γ : C(ℝ, ball (0 : ℂ) 1)) (hΓ : ∀ s, p (Γ s) = γ (Circle.exp (2 * Real.pi * s)))
    {G : ℂ → ℂ} (hG : IsDiskAutPlus G)
    (hGπ : ∀ z : ℂ, ‖z‖ < 1 → p (G z) = p z)
    (hGΓ : ∀ s, (Γ (s + 1) : ℂ) = G (Γ s))
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) {x k : ℝ} (hk : 0 < k) (hk₁ : k ≠ 1)
    (hGnorm : ∀ z : ℂ, ‖z‖ < 1 → cayleyAt ζ (G z) - x = k * (cayleyAt ζ z - x)) :
    ∃ Δ : C(ℝ, ball (0 : ℂ) 1),
      (∀ s, p (Δ s) = β (Circle.exp (2 * Real.pi * s))) ∧
      ∃ q : Path (cayleyLow ζ x) ζ, ∀ t : I, t ≠ 0 → t ≠ 1 → ∃ s : ℝ, q t = (Δ s : ℂ) := by
  obtain ⟨Δ, hΔ, hGΔ⟩ := hp.exists_periodic_lift_of_homotopic γ β hγβ Γ hΓ hG hGπ hGΓ
  refine ⟨Δ, hΔ, exists_path_of_dilation_lift Δ hζ hk hk₁
    (fun s => cayleyAt_sub_im_pos hζ (mem_ball_zero_iff.1 (Δ s).2) x) ?_⟩
  intro s
  rw [hGΔ]
  exact hGnorm _ (mem_ball_zero_iff.1 (Δ s).2)

end MS.IsHoloDiscCover

end Thurston
