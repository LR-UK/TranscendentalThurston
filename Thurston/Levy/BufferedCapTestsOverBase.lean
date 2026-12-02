module

public import Thurston.Levy.BufferedPlacedCapCollar
public import Thurston.Topology.AnnulusNearCore

@[expose] public section

/-! # Buffered tests for the placed coefficients of a limiting cap -/

open Set Function Metric Topology TauCeti
open scoped ContDiff Manifold
noncomputable section
namespace Thurston

/-- A cap of a finite aligned cover can be tested in the larger cut
and on one compact collar of the same end of the stable base. -/
theorem exists_buffered_cap_test_over_stable_component
    {B X : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ω B]
    [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    (D : PuncturedEndAtlas B) (A : PuncturedEndAtlas X)
    (t : A.Index → ℝ) (ht : ∀ i, 0 < t i) (ht₁ : ∀ i, t i < 1)
    (p : X → B) (i : A.Index) (κ : D.Index) {d : ℕ} (hd : 0 < d)
    (hPower : ∀ z, p (A.cap i z) = D.cap κ (puncturedDiscPow hd.ne' z))
    {r : ℝ} (htr : t i < r) (hr : r < 1) :
    let f := (puncturedEndChart A.cap A.embedding i).symm
    let K := (⋃ j, A.cap j '' {z | ‖(z : ℂ)‖ < t j})ᶜ
    ∃ U L : Set ℂ, IsOpen U ∧ U ⊆ unitDiscPuncturedOpen ∧ IsCompact L ∧
      L ⊆ unitDiscPuncturedOpen ∧
      MapsTo (fun z : ℂ => z ^ d) U (interior L) ∧
      MapsTo f U (interior K) ∧ sphere (0 : ℂ) r ⊆ U ∧
      (∀ z ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f z) ∧
      EqOn (p ∘ f) ((puncturedEndChart D.cap D.embedding κ).symm ∘ (fun z : ℂ => z ^ d)) U := by
  intro f K
  obtain ⟨U, L, hU, hUd, hL, hLd, hPow, hF, hCircle, hHol⟩ :=
    exists_buffered_cap_collar_inside_cut A t ht ht₁ i htr hr hd
  have hSphere : sphere (0 : ℂ) r ⊆ U := by
    rw [← range_complex_mul_circle ((ht i).trans htr)]
    rintro _ ⟨z, rfl⟩
    exact hCircle (mem_univ z)
  refine ⟨U, L, hU, hUd, hL, hLd, hPow, hF, hSphere, hHol, ?_⟩
  intro z hz
  let z' : unitDiscPuncturedOpen := ⟨z, hUd hz⟩
  let w := puncturedDiscPow hd.ne' z'
  have hw : (w : ℂ) = z ^ d := coe_puncturedDiscPow_apply hd.ne' z'
  change p (f z) = (puncturedEndChart D.cap D.embedding κ).symm (z ^ d)
  rw [show f z = A.cap i z' from puncturedEndChart_symm A.cap A.embedding i z',
    ← hw, puncturedEndChart_symm D.cap D.embedding κ w]
  exact hPower z'

end Thurston
