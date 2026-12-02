module

public import Thurston.Levy.FilledCapDifferentialOrders
public import Thurston.Levy.AlignedEndAtlasOrders
public import LiZhongQC.Lemmas.SchottkyClosedGenus

@[expose] public section

/-! # The finite orders and pole counts throughout an aligned cap tower -/

open Set Filter Function Topology MeasureTheory LiZhongQC TauCeti
open scoped ContDiff Manifold ENNReal Classical
noncomputable section
namespace Thurston

universe u v

/-- Use the inverse of the end coordinate throughout, so the same
coefficient defines its order, its winding and the actual collar tests. -/
theorem exists_finite_orders_of_cap_atlas
    {X : Type u} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [SecondCountableTopology X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [MeasurableSpace X] [BorelSpace X]
    (A : PuncturedEndAtlas X) (x : X) {q : X → ℂ → ℂ}
    (hq : IsHolQuadDiff q) (hFin : quadDiffNorm q ≠ ⊤) (hNe : q ≠ 0) :
    letI : Finite A.Index := A.index_finite
    letI := Fintype.ofFinite A.Index
    let f (i : A.Index) (z : ℂ) := pbQD q (puncturedEndChart A.cap A.embedding i).symm z z
    ∃ m : A.Index → ℤ, (∀ i, MeromorphicAt (f i) 0 ∧ meromorphicOrderAt (f i) 0 = (m i : WithTop ℤ) ∧
      -1 ≤ m i) ∧ (HasGenus (PunctureFilling A.cap) 0 → 4 ≤ (Finset.univ.filter fun j => m j = -1).card) := by
  intro f
  let : Finite A.Index := A.index_finite
  let Z := PunctureFilling A.cap
  let : T2Space Z := A.hausdorff_filling
  let : CompactSpace Z := A.compact_filling
  let := punctureFillingChartedSpace A.cap A.embedding
  let : IsManifold 𝓘(ℂ) ω Z := isManifold_punctureFilling A.cap A.embedding A.disjoint A.holomorphic
  let : ConnectedSpace Z := PunctureFilling.connectedSpace
  obtain ⟨g, hg⟩ := closed_surface_has_genus (S := Z)
  obtain ⟨m, hm, hFour⟩ := exists_finite_meromorphic_cap_orders A.cap A.embedding A.disjoint A.holomorphic
    hg x hq hFin hNe
  refine ⟨m, ?_, hFour⟩
  intro i
  let U := unitDiscPuncturedOpen
  have he : EqOn (puncturedEndChart A.cap A.embedding i).symm (totalPuncturedCap A.cap x i) U := by
    intro z hz
    have hz' : z ∈ Metric.ball (0 : ℂ) 1 \ {0} := hz
    rw [puncturedEndChart_symm A.cap A.embedding i ⟨z, hz⟩, totalPuncturedCap, dite_eq_left hz']
  have hU : ∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), z ∈ (U : Set ℂ) := by
    apply eventually_nhdsWithin_iff.2
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz hz'
    exact ⟨hz, hz'⟩
  have hEq : f i =ᶠ[𝓝[≠] (0 : ℂ)] fun z => pbQD q (totalPuncturedCap A.cap x i) z z := by
    filter_upwards [hU] with z hz
    apply pbQD_diagonal_congr_of_eventuallyEq
    filter_upwards [U.isOpen.mem_nhds hz] with w hw
    exact he hw
  obtain ⟨hM, hO, hPole⟩ := hm i
  have hM' := hM.congr hEq.symm
  exact ⟨hM', (meromorphicOrderAt_congr hEq).trans hO, hPole⟩

end Thurston
