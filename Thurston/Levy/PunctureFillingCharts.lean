module

public import Thurston.Levy.FilledPowerMaps
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions

@[expose] public section

/-! # Complex charts on a surface with its finite ends filled -/

open Set Metric Topology TauCeti
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

local notation "𝔻" => Set.Elem (ball (0 : ℂ) 1)
local notation "𝔻*" => Set.Elem (ball (0 : ℂ) 1 \ {0})

variable {E I : Type*} [TopologicalSpace E] [ChartedSpace ℂ E]
  (φ : I → 𝔻* → E) (hφ : ∀ i, IsOpenEmbedding (φ i))

/-- The old charts extend to charts with source in the open punctured part. -/
def fillingInteriorChart (e : OpenPartialHomeomorph E ℂ) :
    OpenPartialHomeomorph (PunctureFilling φ) ℂ :=
  e.lift_openEmbedding (PunctureFilling.isOpenEmbedding_incl fun i => (hφ i).continuous)

/-- Coordinates on each added disc, including the added point. -/
def fillingDiscChart (i : I) : OpenPartialHomeomorph (PunctureFilling φ) ℂ :=
  let U : TopologicalSpace.Opens ℂ := ⟨ball (0 : ℂ) 1, isOpen_ball⟩
  let hU : Nonempty U := ⟨⟨0, mem_ball_self one_pos⟩⟩
  (U.openPartialHomeomorphSubtypeCoe hU).lift_openEmbedding
    (PunctureFilling.isOpenEmbedding_disc (fun j => (hφ j).continuous) (hφ i))

@[simp]
theorem fillingInteriorChart_apply (e : OpenPartialHomeomorph E ℂ) (x : E) :
    fillingInteriorChart φ hφ e (PunctureFilling.incl φ x) = e x :=
  OpenPartialHomeomorph.lift_openEmbedding_apply _ _

@[simp]
theorem fillingDiscChart_apply (i : I) (z : 𝔻) :
    fillingDiscChart φ hφ i (PunctureFilling.disc φ i z) = (z : ℂ) := by
  unfold fillingDiscChart
  exact OpenPartialHomeomorph.lift_openEmbedding_apply _
    (PunctureFilling.isOpenEmbedding_disc (fun j => (hφ j).continuous) (hφ i))

@[simp]
theorem fillingInteriorChart_source (e : OpenPartialHomeomorph E ℂ) :
    (fillingInteriorChart φ hφ e).source = PunctureFilling.incl φ '' e.source := rfl

@[simp]
theorem fillingInteriorChart_target (e : OpenPartialHomeomorph E ℂ) :
    (fillingInteriorChart φ hφ e).target = e.target := rfl

@[simp]
theorem fillingInteriorChart_symm (e : OpenPartialHomeomorph E ℂ) (z : ℂ) :
    (fillingInteriorChart φ hφ e).symm z = PunctureFilling.incl φ (e.symm z) := rfl

@[simp]
theorem fillingDiscChart_source (i : I) :
    (fillingDiscChart φ hφ i).source = range (PunctureFilling.disc φ i) := by
  simp [fillingDiscChart]

@[simp]
theorem fillingDiscChart_target (i : I) : (fillingDiscChart φ hφ i).target = ball 0 1 := by
  simp [fillingDiscChart]

@[simp]
theorem fillingDiscChart_symm (i : I) (z : 𝔻) :
    (fillingDiscChart φ hφ i).symm z = PunctureFilling.disc φ i z := by
  have hz : PunctureFilling.disc φ i z ∈ (fillingDiscChart φ hφ i).source := by
    rw [fillingDiscChart_source]
    exact mem_range_self z
  simpa only [fillingDiscChart_apply] using (fillingDiscChart φ hφ i).left_inv hz

/-- The atlas is the union of the lifted original atlas and the filled-disc
charts, with the original preferred chart retained on the punctured part. -/
@[instance_reducible]
def punctureFillingChartedSpace : ChartedSpace ℂ (PunctureFilling φ) := by
  classical
  let b (y : PunctureFilling φ) (hy : y ∉ range (PunctureFilling.incl φ)) :
      y ∈ range (PunctureFilling.center φ) := PunctureFilling.compl_range_incl ▸ hy
  let c (y : PunctureFilling φ) :=
    if hy : y ∈ range (PunctureFilling.incl φ) then
      fillingInteriorChart φ hφ (chartAt ℂ hy.choose)
    else
      fillingDiscChart φ hφ (b y hy).choose
  refine {
    atlas := fillingInteriorChart φ hφ '' atlas ℂ E ∪ range (fillingDiscChart φ hφ)
    chartAt := c
    mem_chart_source := ?_
    chart_mem_atlas := ?_ }
  · intro y
    by_cases hy : y ∈ range (PunctureFilling.incl φ)
    · change y ∈ (c y).source
      simp only [c, dite_eq_left hy, fillingInteriorChart_source]
      exact ⟨hy.choose, mem_chart_source ℂ _, hy.choose_spec⟩
    · change y ∈ (c y).source
      simp only [c, dite_eq_right hy, fillingDiscChart_source]
      exact ⟨0, (PunctureFilling.disc_zero (φ := φ) _).trans (b y hy).choose_spec⟩
  · intro y
    by_cases hy : y ∈ range (PunctureFilling.incl φ)
    · simp only [c, dite_eq_left hy]
      exact Or.inl (mem_image_of_mem _ (chart_mem_atlas ℂ _))
    · simp only [c, dite_eq_right hy]
      exact Or.inr (mem_range_self _)

end Thurston
