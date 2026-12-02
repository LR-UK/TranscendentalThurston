module

public import Thurston.Obstruction.AnnularLiftBound
public import Thurston.Cylinder.MarkedGeometricLifts

@[expose] public section

/-! # Simultaneous serial bound for lifts of disjoint target annuli -/

open Set Function SurfaceDynamics LiZhongQC
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

variable {E X Y : Type*} [TopologicalSpace E] [T2Space E] [ChartedSpace ℂ E]
  [IsManifold 𝓘(ℂ) ω E] [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ChartedSpace ℂ Y]
  [IsManifold 𝓘(ℂ) ω Y]

/-- Lifts to one marked class of any disjoint family of core annuli satisfy the
serial inequality, with one contribution for every distinct closed core lift. -/
theorem tsum_mod_div_degree_le_curveMod
    {p : E → X} (cov : IsCoveringMap p)
    (hp : ∀ z, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) p z)
    {A : Finset Y} {π : ℂ → Y} (hπ : MS.IsHoloDiscCover (A : Set Y) π)
    (J : C(E, puncturedOpens A)) (hJi : Injective J)
    (hJh : ∀ z, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) J z)
    (α : CurveRep A) {ι : Type*} (β : ι → C(Circle, X))
    (hβ : ∀ j, Injective (β j)) (D : ι → ConfAnnulus X)
    (hD : ∀ j, (D j).HasCore (β j))
    (hdisj : Pairwise fun i j => Disjoint (D i).image (D j).image) :
    (∑' L : Σ j, {L : ClosedCircleLiftImage p (β j) //
        UnorientedHomotopic (J.comp L.choose.loop) α.loop},
      (D L.1).mod * ((L.2.1.choose.degree : ℕ) : ℝ≥0∞)⁻¹) ≤ curveMod α.loop := by
  let C (j : ι) := {L : ClosedCircleLiftImage p (β j) //
    UnorientedHomotopic (J.comp L.choose.loop) α.loop}
  have hex j : ∃ F : C j → ConfAnnulus (puncturedOpens A),
      (∀ L, (F L).HasCore α.loop) ∧
      (Pairwise fun L L' => Disjoint (F L).image (F L').image) ∧
      (∀ L, (F L).mod = (D j).mod * ((L.1.choose.degree : ℕ) : ℝ≥0∞)⁻¹) ∧
      ∀ L y, y ∈ (F L).image → ∃ x, J x = y ∧ p x ∈ (D j).image :=
    exists_liftAnnuli_of_target_annulus cov hp J hJi hJh α (hβ j) (D j) (hD j)
  choose F hF hd hm hpre using hex
  let G (L : Σ j, C j) := F L.1 L.2
  have hpair : Pairwise fun L L' => Disjoint (G L).image (G L').image := by
    rintro ⟨i, L⟩ ⟨j, L'⟩ hne
    by_cases hij : i = j
    · subst j
      exact hd i (fun h => hne (congrArg (Sigma.mk i) h))
    · rw [Set.disjoint_left]
      intro y hy hy'
      obtain ⟨u, hu, huD⟩ := hpre i L y hy
      obtain ⟨v, hv, hvD⟩ := hpre j L' y hy'
      have e : u = v := hJi (hu.trans hv.symm)
      exact Set.disjoint_left.1 (hdisj hij) huD (e.symm ▸ hvD)
  exact tsum_le_curveMod_puncturedOpens hπ G α.essential α.nonperipheral
    (fun L => hF L.1 L.2) hpair _ (fun L => hm L.1 L.2)

end Thurston
