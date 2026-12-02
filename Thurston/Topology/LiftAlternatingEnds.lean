module

public import Thurston.Topology.HyperbolicLiftEndpoints
public import Thurston.Topology.Parabolic
public import LiZhongQC.Ch05.S20_SchwarzDomains

@[expose] public section

/-! # Alternating lifted endpoints force intersection -/

open Set Metric Complex Topology unitInterval LiZhongQC TauCeti
open scoped Real

namespace Thurston

private theorem mem_disc_or_endpoint
    {a b : ℂ} (Γ : C(ℝ, ball (0 : ℂ) 1)) (p : Path a b)
    (hp : ∀ t : I, t ≠ 0 → t ≠ 1 → ∃ s : ℝ, p t = (Γ s : ℂ))
    (t : I) : p t ∈ unitDisc ∨ p t = a ∨ p t = b := by
  rcases eq_or_ne t 0 with rfl | ht₀
  · exact Or.inr (Or.inl p.source)
  rcases eq_or_ne t 1 with rfl | ht₁
  · exact Or.inr (Or.inr p.target)
  obtain ⟨s, hs⟩ := hp t ht₀ ht₁
  exact Or.inl (hs.symm ▸ (Γ s).2)

/-- Two lifted curves with alternating ends have a common interior point. -/
theorem lifts_intersect_of_alternating_ends
    (Γ Δ : C(ℝ, ball (0 : ℂ) 1)) {a b c d : ℝ}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hda : d < a + 2 * π)
    (p : Path (Complex.exp (a * Complex.I)) (Complex.exp (c * Complex.I)))
    (q : Path (Complex.exp (b * Complex.I)) (Complex.exp (d * Complex.I)))
    (hp : ∀ t : I, t ≠ 0 → t ≠ 1 → ∃ s : ℝ, p t = (Γ s : ℂ))
    (hq : ∀ t : I, t ≠ 0 → t ≠ 1 → ∃ s : ℝ, q t = (Δ s : ℂ)) :
    ∃ s t : ℝ, Γ s = Δ t := by
  obtain ⟨v, w, he⟩ := s20g_crossing hab hbc hcd hda p q
    (mem_disc_or_endpoint Γ p hp) (mem_disc_or_endpoint Δ q hq)
  have ha : ∀ z ∈ unitDisc, Complex.exp (a * Complex.I) ≠ z := by
    intro z hz h
    have hzn := mem_ball_zero_iff.1 hz
    rw [← h, Complex.norm_exp_ofReal_mul_I] at hzn
    exact lt_irrefl _ hzn
  have hc : ∀ z ∈ unitDisc, Complex.exp (c * Complex.I) ≠ z := by
    intro z hz h
    have hzn := mem_ball_zero_iff.1 hz
    rw [← h, Complex.norm_exp_ofReal_mul_I] at hzn
    exact lt_irrefl _ hzn
  have hv₀ : v ≠ 0 := by
    intro h
    rw [h, p.source] at he
    rcases mem_disc_or_endpoint Δ q hq w with hd | hb | hd
    · exact ha _ hd he
    · exact s20g_b_exp_ne (a := a) (b := b) (by linarith) (by linarith) (he.trans hb)
    · exact s20g_b_exp_ne (a := a) (b := d) (by linarith) (by linarith) (he.trans hd)
  have hv₁ : v ≠ 1 := by
    intro h
    rw [h, p.target] at he
    rcases mem_disc_or_endpoint Δ q hq w with hd | hb | hd
    · exact hc _ hd he
    · exact s20g_b_exp_ne (a := b) (b := c) (by linarith) (by linarith) (he.trans hb).symm
    · exact s20g_b_exp_ne (a := c) (b := d) (by linarith) (by linarith) (he.trans hd)
  obtain ⟨s, hs⟩ := hp v hv₀ hv₁
  have hw : q w ∈ unitDisc := he ▸ (hs.symm ▸ (Γ s).2)
  have hw₀ : w ≠ 0 := by
    intro h
    rw [h, q.source] at hw
    exact (not_lt_of_ge (by simp [Complex.norm_exp_ofReal_mul_I]))
      (mem_ball_zero_iff.1 hw)
  have hw₁ : w ≠ 1 := by
    intro h
    rw [h, q.target] at hw
    exact (not_lt_of_ge (by simp [Complex.norm_exp_ofReal_mul_I]))
      (mem_ball_zero_iff.1 hw)
  obtain ⟨t, ht⟩ := hq w hw₀ hw₁
  exact ⟨s, t, Subtype.ext (hs.symm.trans (he.trans ht))⟩

namespace MS.IsHoloDiscCover

/-- Every representative of the same free homotopy class has a lift
with the same ordered pair of ends. -/
theorem exists_lifts_with_common_ends
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X] [CompactSpace X]
    {A : Set X} (hA : A.Finite) {pCover : ℂ → X} (hπ : IsHoloDiscCover A pCover)
    (γ : C(Circle, (Aᶜ : Set X))) (hess : IsEssentialLoop γ)
    (hnp : ¬ ∃ a ∈ A, ∀ U ∈ 𝓝 a, ∃ γ' : C(Circle, (Aᶜ : Set X)),
      γ'.Homotopic γ ∧ ∀ θ, (γ' θ : X) ∈ U)
    (w₀ : ball (0 : ℂ) 1) (hw₀ : pCover w₀ = γ 1) :
    ∃ a b : ℂ, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ a ≠ b ∧
      ∀ β : C(Circle, (Aᶜ : Set X)), γ.Homotopic β →
        ∃ Γ : C(ℝ, ball (0 : ℂ) 1),
          (∀ s, pCover (Γ s) = β (Circle.exp (2 * Real.pi * s))) ∧
          ∃ p : Path a b, ∀ t : I, t ≠ 0 → t ≠ 1 → ∃ s : ℝ, p t = (Γ s : ℂ) := by
  obtain ⟨Γ, -, hΓ, G, hG, hGπ, hGΓ, ζ, hζ, x, k, hk, hk₁, hGnorm⟩ :=
    hπ.exists_dilation_normal_form hA γ hess hnp w₀ hw₀
  refine ⟨cayleyLow ζ x, ζ, norm_cayleyLow hζ x, hζ, cayleyLow_ne hζ x, ?_⟩
  intro β hγβ
  exact hπ.exists_lift_with_dilation_ends γ β hγβ Γ hΓ hG hGπ hGΓ hζ hk hk₁ hGnorm

end MS.IsHoloDiscCover

end Thurston

