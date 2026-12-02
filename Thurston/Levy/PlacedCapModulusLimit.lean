module

public import Thurston.Levy.PlacedCapCircleLift
public import Thurston.Levy.CapShortening

@[expose] public section

/-! # Modulus growth for the placed cap classes -/

open Set Function Filter Topology LiZhongQC
open scoped ContDiff Manifold ENNReal
noncomputable section
namespace Thurston

/-- The closed cap lift has a fixed finite degree, so it inherits
diverging modulus from its base annulus even in the full marked
surface containing the regular cover. -/
theorem tendsto_curveMod_top_of_placed_cap_lifts
    {X Y Z : ℕ → Type*}
    [∀ n, TopologicalSpace (X n)] [∀ n, T2Space (X n)] [∀ n, ChartedSpace ℂ (X n)]
    [∀ n, IsManifold 𝓘(ℂ) ω (X n)]
    [∀ n, TopologicalSpace (Y n)] [∀ n, ChartedSpace ℂ (Y n)] [∀ n, IsManifold 𝓘(ℂ) ω (Y n)]
    [∀ n, TopologicalSpace (Z n)] [∀ n, ChartedSpace ℂ (Z n)]
    (p : (n : ℕ) → Y n → X n) (hp : ∀ n, IsCoveringMap (p n))
    (hpd : ∀ n y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (p n) y)
    (J : ∀ n, C(Y n, Z n)) (hJ : ∀ n, Injective (J n))
    (hJh : ∀ n y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (J n) y)
    (D : ∀ n, ConfAnnulus (X n)) (hD : Tendsto (fun n => (D n).mod) atTop (𝓝 ⊤))
    (α : ∀ n, C(Circle, Z n)) (β : ∀ n, C(Circle, X n))
    (hβ : ∀ᶠ n in atTop, (β n).Homotopic (D n).core)
    {d : ℕ} (hd : 0 < d)
    (hL : ∀ᶠ n in atTop, ∃ L : ClosedCircleLift (p n) (β n),
      L.degree = d ∧ UnorientedHomotopic ((J n).comp L.loop) (α n)) :
    Tendsto (fun n => curveMod (α n)) atTop (𝓝 ⊤) := by
  let a : ℝ≥0∞ := (d : ℝ≥0∞)⁻¹
  have hFin : a ≠ ⊤ := by simp [a, hd.ne']
  have ha : a ≠ 0 := by simp [a]
  have hMul := ENNReal.Tendsto.mul_const (b := a) hD (Or.inr hFin)
  have hTop : (⊤ : ℝ≥0∞) * a = ⊤ := ENNReal.top_mul ha
  rw [hTop] at hMul
  apply tendsto_nhds_top_mono hMul
  filter_upwards [hL, hβ] with n ⟨L, hdeg, hCls⟩ hHom
  have h := closed_cap_lift_modulus_ge_of_target_homotopy
    (hp n) (hpd n) (J n) (hJ n) (hJh n) (D n) hHom L hCls
  simpa only [a, hdeg] using h

end Thurston

