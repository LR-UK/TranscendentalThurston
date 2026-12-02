module

public import Thurston.Topology.PlanarCollaredAnnulus
public import Thurston.Topology.RoundAnnulusEndChart
public import Thurston.Topology.AnalyticCircleCollar

@[expose] public section

/-! # Holomorphic extension across the two collared ends -/

open Set Function Metric Topology LiZhongQC

noncomputable section

namespace Thurston

/-- Uniformisation of an annulus extends holomorphically and injectively across
each analytic boundary collar, taking it onto the corresponding round circle. -/
theorem exists_holomorphic_end_extensions
    {W : Set ℂ} {C : Bool → Set ℂ} (D : ∀ i, PlanarAnnularCollar W (C i))
    (hK : IsCompact (W ∪ C false ∪ C true)) {R : ℝ} (hR : 1 < R)
    {f : ℂ → ℂ} (hf : IsHomeomorphOnto f W (annulus 1 R))
    (hfd : DifferentiableOn ℂ f W) :
    ∃ p : Bool → Bool, Function.Injective p ∧ ∀ i, ∃ a b : ℝ, 0 < a ∧ a < 1 ∧
      1 < b ∧ (annulus a b ⊆ annulus (D i).low (D i).high) ∧
      ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (annulus a b) ∧ InjOn F (annulus a b) ∧
        EqOn F (f ∘ (D i).e) (annulus 1 b) ∧
        F '' sphere 0 1 = sphere 0 (if p i then (1 : ℝ) else R) := by
  obtain ⟨p, hp, hForward, hBackward⟩ :=
    exists_planar_collar_end_correspondence D hK one_pos hR hf
  refine ⟨p, hp, fun i => ?_⟩
  let A := D i
  let J := roundAnnulusEndChart R (p i)
  let g (z : ℂ) := f (A.e z)
  let T (z : ℂ) := J (g z)
  have hR₀ : 0 < R := zero_lt_one.trans hR
  have hJ := roundAnnulusEndChart_involutive hR₀ (p i)
  have hSub : annulus 1 A.high ⊆ annulus A.low A.high :=
    annulus_subset_annulus A.low_lt_one.le le_rfl
  have hAW : MapsTo A.e (annulus 1 A.high) W :=
    fun z hz => (A.interior_iff z (hSub hz)).2 hz.1
  have hF : MapsTo f W (annulus 1 R) := fun _ hz => hf.2.2.1.subset (mem_image_of_mem f hz)
  have hg := hF.comp hAW
  have hTd : DifferentiableOn ℂ T (annulus 1 A.high) := by
    have hgd := hfd.comp (A.holo.mono hSub) hAW
    intro z hz
    have hgz : g z ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans (hg hz).1)
    exact (roundAnnulusEndChart_differentiableAt R (p i) hgz).comp_differentiableWithinAt
      z (hgd z hz)
  have hTi : InjOn T (annulus 1 A.high) := fun z hz w hw h =>
    A.inj (hSub hz) (hSub hw) (hf.2.1 (hAW hz) (hAW hw) (hJ.injective h))
  have hTm : MapsTo T (annulus 1 A.high) (annulus 1 R) :=
    (roundAnnulusEndChart_mapsTo hR (p i)).comp hg
  have hApproach (ε : ℝ) (hε : 0 < ε) :
      ∃ δ > 0, ∀ z ∈ annulus 1 A.high, ‖z‖ < 1 + δ → ‖T z‖ < 1 + ε := by
    obtain ⟨η, hη, hJη⟩ := exists_roundAnnulusEndChart_mapsTo_unit_end hR (p i) hε
    obtain ⟨δ, hδ, hδF⟩ := hForward i η hη
    refine ⟨δ, hδ, fun z hz hz' => ?_⟩
    exact (hJη (hδF ⟨z, ⟨hz.1, lt_min hz.2 hz'⟩, rfl⟩)).2
  have hApproach' (δ : ℝ) (hδ : 0 < δ) :
      ∃ ε > 0, ∀ w ∈ annulus 1 R, ‖w‖ < 1 + ε →
        ∃ z ∈ annulus 1 A.high, ‖z‖ < 1 + δ ∧ T z = w := by
    obtain ⟨η, hη, hηF⟩ := hBackward i δ hδ
    obtain ⟨ε, hε, hJε⟩ := exists_roundAnnulusEndChart_mapsTo_end hR (p i) hη
    refine ⟨ε, hε, ?_⟩
    intro w hw hw'
    obtain ⟨_, ⟨z, hz, rfl⟩, hzw⟩ := hηF (hJε ⟨hw, hw'⟩)
    exact ⟨z, ⟨hz.1, hz.2.trans_le (min_le_left _ _)⟩,
      hz.2.trans_le (min_le_right _ _), by
        change J (f (A.e z)) = w
        rw [hzw]
        exact hJ w⟩
  obtain ⟨H, hHd, hHi, hHe, hH₀, hHS⟩ :=
    exists_reflected_outside_circle_collar A.one_lt_high hR hTd hTi hTm hApproach hApproach'
  let a := max A.low A.high⁻¹
  have ha₀ : 0 < a := A.low_pos.trans_le (le_max_left _ _)
  have ha₁ : a < 1 := max_lt A.low_lt_one (inv_lt_one_of_one_lt₀ A.one_lt_high)
  have hRev : annulus a A.high ⊆ annulus A.high⁻¹ A.high :=
    annulus_subset_annulus (le_max_right _ _) le_rfl
  refine ⟨a, A.high, ha₀, ha₁, A.one_lt_high,
    annulus_subset_annulus (le_max_left _ _) le_rfl, J ∘ H, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact (roundAnnulusEndChart_differentiableAt R (p i) (hH₀ _ (hRev hz))).comp_differentiableWithinAt
      z (hHd.mono hRev z hz)
  · exact fun _ hz _ hw he => hHi (hRev hz) (hRev hw) (hJ.injective he)
  · intro z hz
    change J (H z) = g z
    rw [hHe hz]
    exact hJ _
  · calc
      (J ∘ H) '' sphere 0 1 = J '' (H '' sphere 0 1) := (image_image J H (sphere (0 : ℂ) 1)).symm
      _ = _ := by rw [hHS]; exact roundAnnulusEndChart_image_sphere hR₀ (p i)

end Thurston
