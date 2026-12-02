module

public import Thurston.Levy.AlignedEndAtlasesOverBase
public import Thurston.Levy.PuncturedCapTowerCores

@[expose] public section

/-! # The common cap cuts are pulled back from the stable component -/

open Set Function Metric Topology TauCeti
open scoped ContDiff Manifold
noncomputable section
namespace Thurston

universe u

/-- Relative radii throughout the aligned tower have the stated total
power over the stable component. -/
theorem pow_of_compatible_tower_radii
    {N : ℕ} {I : Fin (N + 1) → Type*}
    (κ : ∀ j : Fin N, I j.succ → I j.castSucc)
    (d : ∀ j : Fin N, I j.succ → ℕ) (e : ∀ j, I j → ℕ)
    (he₀ : ∀ i, e 0 i = 1)
    (he : ∀ (j : Fin N) i, e j.succ i = d j i * e j.castSucc (κ j i))
    (r : ∀ j, I j → ℝ) {r₀ : ℝ} (hr₀ : ∀ i, r 0 i = r₀)
    (hr : ∀ (j : Fin N) i, r j.succ i ^ d j i = r j.castSucc (κ j i)) :
    ∀ j i, r j i ^ e j i = r₀ := by
  apply Fin.induction
  · intro i
    rw [he₀, pow_one, hr₀]
  · intro j h i
    rw [he, pow_mul, hr, h]

/-- If the radii have the same total power over the base, their cut
cores are precisely the inverse images of the common base cut. -/
theorem stable_base_preimage_eq_tower_cut
    {N : ℕ} {B : Type u} {X : Fin (N + 1) → Type u}
    [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ω B]
    [∀ j, TopologicalSpace (X j)] [∀ j, ChartedSpace ℂ (X j)] [∀ j, IsManifold 𝓘(ℂ) ω (X j)]
    (D : PuncturedEndAtlas B) (A : ∀ j, PuncturedEndAtlas (X j))
    (G : ∀ j, X j → B) (ι : ∀ j, (A j).Index → D.Index)
    (e : ∀ j, (A j).Index → ℕ) (he : ∀ j i, 0 < e j i)
    (hP : ∀ j i z, G j ((A j).cap i z) = D.cap (ι j i) (puncturedDiscPow (he j i).ne' z))
    (hC : ∀ j x, G j x ∈ ⋃ i, range (D.cap i) → ∃ i, x ∈ range ((A j).cap i))
    (r : ∀ j, (A j).Index → ℝ) (hr : ∀ j i, 0 ≤ r j i) {r₀ : ℝ}
    (hR : ∀ j i, r j i ^ e j i = r₀) :
    ∀ j, G j ⁻¹' (⋃ i, D.cap i '' {z | ‖(z : ℂ)‖ < r₀})ᶜ =
      (⋃ i, (A j).cap i '' {z | ‖(z : ℂ)‖ < r j i})ᶜ := by
  intro j
  exact preimage_punctured_cap_core_eq_of_power_models (A j).cap D.cap
    (fun i => (D.embedding i).injective) D.disjoint (ι j) (e j) (he j) (hP j) (hC j)
    (fun _ => r₀) (r j) (hr j) (hR j)

end Thurston
