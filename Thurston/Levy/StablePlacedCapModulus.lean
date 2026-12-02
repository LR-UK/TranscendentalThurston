module

public import Thurston.Levy.PlacedCapModulusLimit
public import Thurston.Levy.StableCompactComponents

@[expose] public section

/-! # Diverging modulus of a placed cap from its actual endpoint cover -/

open Set Filter Function Metric Topology LiZhongQC
open scoped ContDiff Manifold ENNReal
noncomputable section
namespace Thurston

/-- A placed cap of any fixed degree over a long base annulus inherits
diverging modulus on the marked surface containing the cover. -/
theorem tendsto_curveMod_top_of_stable_end_power_cap
    {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ω B]
    {X Y Z : ℕ → Type*}
    [∀ n, TopologicalSpace (X n)] [∀ n, T2Space (X n)] [∀ n, ChartedSpace ℂ (X n)]
    [∀ n, IsManifold 𝓘(ℂ) ω (X n)] [∀ n, TopologicalSpace (Y n)] [∀ n, ChartedSpace ℂ (Y n)]
    [∀ n, IsManifold 𝓘(ℂ) ω (Y n)] [∀ n, TopologicalSpace (Z n)] [∀ n, ChartedSpace ℂ (Z n)]
    {b : B} {E : StableConformalPlacements (X := X) b}
    {D : PuncturedEndAtlas B} (Dends : StableComponentEnds E D) (i : D.Index)
    {r : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    (p : ∀ n, Y n → X n) (hp : ∀ n, IsCoveringMap (p n))
    (hpHol : ∀ n y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (p n) y)
    (J : ∀ n, C(Y n, Z n)) (hJ : ∀ n, Injective (J n))
    (hJHol : ∀ n y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (J n) y)
    (α : ∀ n, C(Circle, Y n)) {d : ℕ} (hd : 0 < d)
    (hα : ∀ᶠ n in atTop, Injective (α n) ∧
      ∃ h : ∀ z, D.cap i (puncturedCapCircle hr hr₁ z) ∈ E.core n,
        ∀ z, p n (α n z) = E.place n
          ⟨D.cap i (puncturedCapCircle hr hr₁ (circlePower (d : ℤ) z)), h _⟩) :
    Tendsto (fun n => curveMod ((J n).comp (α n))) atTop (𝓝 ⊤) := by
  classical
  let R (z : Circle) := D.cap i (puncturedCapCircle hr hr₁ z)
  have hR : Continuous R := (D.embedding i).continuous.comp (puncturedCapCircle hr hr₁).continuous
  let β (n : ℕ) : C(Circle, X n) :=
    if h : ∀ z, R z ∈ E.core n then (E.place n).comp ⟨fun z => ⟨R z, h z⟩, hR.subtype_mk h⟩
    else ContinuousMap.const _ (E.place n ⟨b, E.base_mem n⟩)
  obtain ⟨A, hA, hHom⟩ := Dends.annuli i hr hr₁
  have hβ : ∀ᶠ n in atTop, (β n).Homotopic (A n).core := by
    filter_upwards [hHom] with n ⟨hn, he⟩
    have hn' : ∀ z, R z ∈ E.core n := hn
    simpa only [β, dite_eq_left hn'] using he
  have hLift : ∀ᶠ n in atTop, ∃ L : ClosedCircleLift (p n) (β n),
      L.degree = d ∧ UnorientedHomotopic ((J n).comp L.loop) ((J n).comp (α n)) := by
    filter_upwards [hα] with n ⟨hInj, hn, hProj⟩
    have hL (z : Circle) : p n (α n z) = (β n) (circlePower (d : ℤ) z) := by
      have hn' : ∀ z, R z ∈ E.core n := hn
      simpa only [β, dite_eq_left hn', ContinuousMap.comp_apply, ContinuousMap.coe_mk] using hProj z
    exact ⟨ClosedCircleLift.of_cap_power (p n) (β n) (α n) hInj hd hL, rfl, UnorientedHomotopic.refl _⟩
  exact tendsto_curveMod_top_of_placed_cap_lifts p hp hpHol J hJ hJHol A hA _ β hβ hd hLift

end Thurston
