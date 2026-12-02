module

public import Thurston.Topology.BandInjective
public import Thurston.Topology.SimpleLoopPower
public import Thurston.Topology.SameDeck

@[expose] public section

/-! # Simple curves whose deck maps share an axis -/

open Set Topology Metric Complex

namespace Thurston.MS.IsHoloDiscCover

/-- If two simple essential nonperipheral loops have periodic
deck maps fixing the same ideal endpoints, they have the same unoriented class. -/
theorem unorientedHomotopic_of_shared_dilation_ends
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X] [CompactSpace X]
    {A : Set X} {p : ℂ → X} (hA : A.Finite) (hp : IsHoloDiscCover A p)
    (γ δ : C(Circle, (Aᶜ : Set X))) (hγs : IsSimpleLoop γ) (hδs : IsSimpleLoop δ)
    (hδe : IsEssentialLoop δ)
    (hδp : ¬ ∃ a ∈ A, ∀ U ∈ 𝓝 a, ∃ α : C(Circle, (Aᶜ : Set X)),
      α.Homotopic δ ∧ ∀ θ, (α θ : X) ∈ U)
    (Γ Δ : C(ℝ, ball (0 : ℂ) 1))
    (hΓ : ∀ s, p (Γ s) = γ (Circle.exp (2 * Real.pi * s)))
    (hΔ : ∀ s, p (Δ s) = δ (Circle.exp (2 * Real.pi * s)))
    {G H : ℂ → ℂ} (hG : IsDiskAutPlus G) (hH : IsDiskAutPlus H)
    (hGp : ∀ z, ‖z‖ < 1 → p (G z) = p z) (hHp : ∀ z, ‖z‖ < 1 → p (H z) = p z)
    (hGΓ : ∀ s, (Γ (s + 1) : ℂ) = G (Γ s)) (hHΔ : ∀ s, (Δ (s + 1) : ℂ) = H (Δ s))
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) {x k : ℝ} (hk : 0 < k) (hk₁ : k ≠ 1)
    (hGchart : ∀ z, ‖z‖ < 1 → cayleyAt ζ (G z) - x = k * (cayleyAt ζ z - x))
    (hHup : H ζ = ζ) (hHlow : H (cayleyLow ζ x) = cayleyLow ζ x) :
    UnorientedHomotopic γ δ := by
  have hGd := isDiskAutPlus_mapsTo_disk G hG
  have hHd := isDiskAutPlus_mapsTo_disk H hH
  obtain ⟨c, hc, hHchart⟩ := dilation_of_fixes_endpoints hζ hH hHup hHlow
  obtain ⟨j, hj⟩ : ∃ j : ℤ, EqOn H (dilDeck ζ x k j) (ball 0 1) := by
    by_contra! hn
    exact false_of_dilation_not_dilDeck hp γ hγs hΓ hGd hGp hGΓ hζ hk hk₁ hGchart hH hHp hc hHchart hn
  let powerLift : C(ℝ, ball (0 : ℂ) 1) := Γ.comp ⟨fun s => s * j, continuous_id.mul continuous_const⟩
  have hPower (s : ℝ) : p (powerLift s) = (γ.comp (circlePower j)) (Circle.exp (2 * Real.pi * s)) := by
    change p (Γ (s * j)) = γ (circlePower j (Circle.exp (2 * Real.pi * s)))
    rw [hΓ, circlePower_exp]
  have hPowerStep (s : ℝ) : (powerLift (s + 1) : ℂ) = H (powerLift s) := by
    change (Γ ((s + 1) * j) : ℂ) = H (Γ (s * j))
    rw [show (s + 1) * (j : ℝ) = s * j + j by ring,
      hj (Γ (s * j)).2, dilDeck_line hGΓ hζ hk hGchart]
  have hhom := homotopic_of_same_deck hp δ (γ.comp (circlePower j)) hΔ hPower hHd hHp
    hHΔ hPowerStep hζ hc hHchart
  have he : UnorientedHomotopic δ γ :=
    (homotopic_core_of_simple_of_homotopic_power hA hp δ γ hδs hδe hδp hhom).2
  exact he.symm

end Thurston.MS.IsHoloDiscCover

