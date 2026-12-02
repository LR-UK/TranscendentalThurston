module

public import Thurston.Levy.AnalyticRoundCoordinate
public import Thurston.Levy.ComplementaryCappingCut
public import Thurston.Levy.PuncturedDifferentialExtension

@[expose] public section

/-! # Round-coordinate models of the added analytic caps -/

open Set Metric Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

local notation "𝔻" => TopologicalSpace.Opens.mk (ball (0 : ℂ) 1) isOpen_ball

/-- The chart of an added unit cap becomes an analytic partial
diffeomorphism on the open unit disc. -/
theorem exists_cap_round_coordinate
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    {c : 𝔻 → Y} (hc : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω c) (he : IsOpenEmbedding c) :
    ∃ e : PartialDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ℂ Y ω,
      e.source = ball 0 1 ∧ ∀ z (hz : z ∈ ball (0 : ℂ) 1), e z = c ⟨z, hz⟩ := by
  let U := 𝔻
  let x₀ : U := ⟨0, mem_ball_self one_pos⟩
  let f : ℂ → Y := c ∘ openInclusionInverse U x₀
  have hU (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : openInclusionInverse U x₀ z = ⟨z, hz⟩ :=
    Subtype.ext (openInclusionInverse_val x₀ (show z ∈ U from hz))
  have hHol (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f z :=
    ((hc (openInclusionInverse U x₀ z)).mdifferentiableAt (by simp)).comp z
      (openInclusionInverse_holomorphic x₀ hz)
  have hE : IsOpenEmbedding (fun z : 𝔻 => f z) := by
    convert he using 1
    funext z
    exact congrArg c (hU z z.2)
  obtain ⟨e, heS, -, heVal⟩ := exists_analytic_partialDiffeomorph_of_round_coordinate
    (by norm_num : (0 : ℝ) < 1) hHol hE
  exact ⟨e, heS, fun z hz => (heVal hz).trans (congrArg c (hU z hz))⟩

/-- Image of a radius cut in the partial coordinate agrees with the
same cut described inside the unit-disc parameter. -/
theorem image_cap_round_coordinate
    {Y : Type*} {e : ℂ → Y} {c : 𝔻 → Y}
    (he : ∀ z (hz : z ∈ ball (0 : ℂ) 1), e z = c ⟨z, hz⟩)
    {s : Set ℂ} (hs : s ⊆ ball 0 1) :
    e '' s = c '' {w : 𝔻 | (w : ℂ) ∈ s} := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨z, hs hz⟩, hz, (he z (hs hz)).symm⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w, hw, he w w.2⟩

/-- The open cut of a cap expressed by its coordinate radius. -/
theorem image_cap_round_coordinate_ball
    {Y : Type*} {e : ℂ → Y} {c : 𝔻 → Y}
    (he : ∀ z (hz : z ∈ ball (0 : ℂ) 1), e z = c ⟨z, hz⟩)
    {r : ℝ} (hr : r ≤ 1) :
    e '' ball 0 r = c '' {w : 𝔻 | ‖(w : ℂ)‖ < r} := by
  rw [image_cap_round_coordinate he (ball_subset_ball hr)]
  congr 1
  ext w
  exact mem_ball_zero_iff

/-- The boundary of a cap cut expressed by its coordinate radius. -/
theorem image_cap_round_coordinate_sphere
    {Y : Type*} {e : ℂ → Y} {c : 𝔻 → Y}
    (he : ∀ z (hz : z ∈ ball (0 : ℂ) 1), e z = c ⟨z, hz⟩)
    {r : ℝ} (hr : r < 1) :
    e '' sphere 0 r = c '' {w : 𝔻 | ‖(w : ℂ)‖ = r} := by
  rw [image_cap_round_coordinate he (sphere_subset_closedBall.trans (closedBall_subset_ball hr))]
  congr 1
  ext w
  exact mem_sphere_zero_iff_norm

end Thurston
