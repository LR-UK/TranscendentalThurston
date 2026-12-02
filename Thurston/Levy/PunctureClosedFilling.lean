module

public import Thurston.Topology.ClosedCoresOfDiscCharts
public import TauCeti.Topology.PunctureFilling

@[expose] public section

/-! # The bordered core of a filled limiting cover -/

open Set Metric Topology TauCeti

namespace Thurston

local notation "𝔻" => Set.Elem (ball (0 : ℂ) 1)
local notation "𝔻*" => Set.Elem (ball (0 : ℂ) 1 \ {0})

/-- Puncture filling gives disjoint filled charts and the exact
bordered core obtained by deleting the smaller open cap discs. -/
theorem exists_closed_disc_filling_of_filled_cover_varying_radii
    {E I : Type*} [TopologicalSpace E]
    (φ : I → 𝔻* → E) (hφ : ∀ i, IsOpenEmbedding (φ i))
    (hsep : Pairwise fun i j => Disjoint (range (φ i)) (range (φ j)))
    (r : I → ℝ) (hr : ∀ i, 0 < r i) (hr₁ : ∀ i, r i < 1) :
    let K : Set (PunctureFilling φ) := (⋃ i, PunctureFilling.disc φ i '' (Subtype.val ⁻¹' ball (0 : ℂ) (r i)))ᶜ
    ∃ F : ClosedDiscFilling I (PunctureFilling φ) K,
      ∀ i, F.boundary i = PunctureFilling.disc φ i '' (Subtype.val ⁻¹' sphere (0 : ℂ) (r i)) := by
  let d := PunctureFilling.disc φ
  have hD (i : I) : IsOpenEmbedding (d i) :=
    PunctureFilling.isOpenEmbedding_disc (fun j => (hφ j).continuous) (hφ i)
  have hDisj : Pairwise fun i j => Disjoint (range (d i)) (range (d j)) := by
    intro i j hij
    apply Set.disjoint_left.2
    rintro _ ⟨z, rfl⟩ ⟨w, he⟩
    by_cases hz : z = 0
    · have heq : d j w = PunctureFilling.center φ i := he.trans (hz ▸ PunctureFilling.disc_zero i)
      exact hij ((PunctureFilling.disc_eq_center_iff.1 heq).2.symm)
    · have hz₀ : (z : ℂ) ≠ 0 := fun h => hz (Subtype.ext h)
      let z₀ : 𝔻* := ⟨z, z.2, hz₀⟩
      have hzEq : PunctureFilling.disc φ i z = PunctureFilling.incl φ (φ i z₀) :=
        PunctureFilling.disc_inclusion i z₀
      obtain ⟨w₀, -, hw₀⟩ := PunctureFilling.disc_eq_incl_iff.1 (he.trans hzEq)
      exact Set.disjoint_left.1 (hsep hij) (mem_range_self z₀) ⟨w₀, hw₀⟩
  exact exists_closed_disc_filling_of_open_disc_charts_varying_radii d hD hDisj r hr hr₁

/-- The same cut radius in each puncture chart gives the corresponding filled core. -/
theorem exists_closed_disc_filling_of_filled_cover
    {E I : Type*} [TopologicalSpace E]
    (φ : I → 𝔻* → E) (hφ : ∀ i, IsOpenEmbedding (φ i))
    (hsep : Pairwise fun i j => Disjoint (range (φ i)) (range (φ j)))
    {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) :
    let K : Set (PunctureFilling φ) := (⋃ i, PunctureFilling.disc φ i '' (Subtype.val ⁻¹' ball (0 : ℂ) r))ᶜ
    ∃ F : ClosedDiscFilling I (PunctureFilling φ) K,
      ∀ i, F.boundary i = PunctureFilling.disc φ i '' (Subtype.val ⁻¹' sphere (0 : ℂ) r) :=
  exists_closed_disc_filling_of_filled_cover_varying_radii φ hφ hsep
    (fun _ => r) (fun _ => hr) (fun _ => hr₁)

end Thurston
