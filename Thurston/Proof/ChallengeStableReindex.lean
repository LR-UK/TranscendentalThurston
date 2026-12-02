module

public import Thurston.Challenge.ClassicalInputs

@[expose] public section

open Set Filter Function

namespace TranscendentalThurston

universe u
variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S]
  {P : SurfacePredicates.{u}} {X : ℕ → MarkedSurface P S} {A : Set S}

/-- The same limit component along a further subsequence. -/
def StableComponent.alongSubsequence (K : StableComponent P A X)
    (s : ℕ → ℕ) (hs : StrictMono s) : StableComponent P A (X ∘ s) where
  limit := K.limit
  compact := K.compact
  hausdorff := K.hausdorff
  connected := K.connected
  ends := K.ends
  core n := K.core (s n)
  core_avoids_ends n := K.core_avoids_ends (s n)
  exhausts L hL hK := hs.tendsto_atTop.eventually (K.exhausts L hL hK)
  place n := K.place (s n)
  injective := hs.tendsto_atTop.eventually K.injective
  place_avoids_marks n := K.place_avoids_marks (s n)
  endChart := K.endChart
  endChart_source := K.endChart_source
  endChart_center := K.endChart_center
  endChart_holomorphic := K.endChart_holomorphic
  endChart_disjoint := K.endChart_disjoint
  movingEndCharts i L hL hSmall := hs.tendsto_atTop.eventually (K.movingEndCharts i L hL hSmall)
  radius := K.radius
  radius_pos := K.radius_pos
  radius_chart := K.radius_chart
  movingChart n := K.movingChart (s n)
  movingChart_holomorphic a ha := hs.tendsto_atTop.eventually (K.movingChart_holomorphic a ha)
  coordinate n := K.coordinate (s n)
  coordinate_agreement a ha L hL hSmall :=
    hs.tendsto_atTop.eventually (K.coordinate_agreement a ha L hL hSmall)
  coordinate_center a ha := hs.tendsto_atTop.eventually (K.coordinate_center a ha)
  coordinate_limit a ha := by
    intro u hu z hz
    obtain ⟨V, hV, hUnif⟩ := K.coordinate_limit a ha u hu z hz
    exact ⟨V, hV, hs.tendsto_atTop.eventually hUnif⟩
  transition_limit a b x ha hb hxa hxb hwa hwb := by
    obtain ⟨U, v, hU, hxU, hUw, hLim, hν⟩ := K.transition_limit a b x ha hb hxa hxb hwa hwb
    refine ⟨U, v ∘ s, hU, hxU, hUw, ?_, hs.tendsto_atTop.eventually hν⟩
    intro u hu z hz
    obtain ⟨V, hV, hUnif⟩ := hLim u hu z hz
    exact ⟨V, hV, hs.tendsto_atTop.eventually hUnif⟩

/-- The same pinching neck along a further subsequence. -/
def PlumbingNeck.alongSubsequence (K : PlumbingNeck P X)
    (s : ℕ → ℕ) (hs : StrictMono s) : PlumbingNeck P (X ∘ s) where
  cutoff := K.cutoff
  cutoff_pos := K.cutoff_pos
  parameter := K.parameter ∘ s
  pinches := K.pinches.comp hs.tendsto_atTop
  annulus n := K.annulus (s n)
  inner_radius n := K.inner_radius (s n)
  outer_radius n := K.outer_radius (s n)

/-- A stable limit and its thin-region covering estimates along the
same further subsequence. -/
def StableLimit.alongSubsequence (G : StableLimit P A X)
    (s : ℕ → ℕ) (hs : StrictMono s) : StableLimit P A (X ∘ s) where
  componentCount := G.componentCount
  component j := (G.component j).alongSubsequence s hs
  neckCount := G.neckCount
  neck i := (G.neck i).alongSubsequence s hs
  neck_avoids_marks i n := G.neck_avoids_marks i (s n)
  cuspRadius := G.cuspRadius
  cuspRadius_pos := G.cuspRadius_pos
  cusp n := G.cusp (s n)
  cusp_source n := G.cusp_source (s n)
  cusp_center n := G.cusp_center (s n)
  cusp_holomorphic n := G.cusp_holomorphic (s n)
  compact_cover T hT r hr hSmall := by
    obtain ⟨K, hK, hCov⟩ := G.compact_cover T hT r hr hSmall
    exact ⟨K, hK, hs.tendsto_atTop.eventually hCov⟩

end TranscendentalThurston


