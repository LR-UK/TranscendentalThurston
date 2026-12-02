module

public import Thurston.Teichmuller.DescentDischarge
public import Thurston.PartialMap.PostsingularSet
public import Thurston.Topology.GenusOfSphereFilling

@[expose] public section

/-! # Standing pullback hypotheses for a discrete map with finite marking -/

open Set Filter Topology SurfaceDynamics LiZhongQC
open scoped Manifold ContDiff

namespace Thurston

variable {S : Type*} [TopologicalSpace S] [T2Space S] {f : LocalMap S}

/-- Finite marked fibres are locally isolated from their neighbours:
at a domain point, discreteness excludes the fibre through the point
and continuity excludes all the other marked values simultaneously. -/
theorem eventually_regDomain_of_discrete_fibres (hf : Continuous f.map) (B : Finset S)
    {x : S} (hx : x ∈ (f.source : Set S))
    (hdisc : ∀ᶠ z in 𝓝[≠] x, f.totalize z ≠ f.totalize x) :
    ∀ᶠ z in 𝓝[≠] x, z ∈ regDomain f (B : Set S) := by
  have hSource : (f.source : Set S) ∈ 𝓝 x := f.source.isOpen.mem_nhds hx
  have hc := (f.continuousOn_totalize hf).continuousAt hSource
  have hB : ∀ᶠ z in 𝓝[≠] x, ∀ b ∈ B, f.totalize z ≠ b := by
    refine (eventually_all_finset B).2 fun b _ => ?_
    by_cases he : f.totalize x = b
    · simpa only [he] using hdisc
    · have hN : {b}ᶜ ∈ 𝓝 (f.totalize x) := isOpen_compl_singleton.mem_nhds he
      exact (hc.eventually hN).filter_mono nhdsWithin_le_nhds
  filter_upwards [mem_of_superset (show (f.source : Set S) ∈ 𝓝[≠] x from nhdsWithin_le_nhds hSource)
    (fun _ h => h), hB] with z hz hmark
  exact ⟨hz, fun h => hmark (f.totalize z) h rfl⟩

/-- Ambient discreteness gives discreteness in the open source,
as needed by the topological marking comparison. -/
theorem eventually_map_ne_of_totalize_ne (x : f.source)
    (hdisc : ∀ᶠ z in 𝓝[≠] (x : S), f.totalize z ≠ f.totalize x) :
    ∀ᶠ z in 𝓝[≠] x, f.map z ≠ f.map x := by
  have h : Tendsto (fun z : f.source => (z : S)) (𝓝[≠] x) (𝓝[≠] (x : S)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨continuous_subtype_val.continuousAt.continuousWithinAt, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact fun he => hz (Subtype.ext he)
  filter_upwards [h.eventually hdisc] with z hz
  simpa only [f.totalize_eq z.2, f.totalize_eq x.2] using hz

variable [ConnectedSpace S] [CompactSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]

/-- A quasiregular discrete map with a finite nonexceptional
postsingular marking supplies the pullback hypotheses directly. -/
theorem PullbackHyp.of_discrete_postsingular_marking {g : ℕ} (hg : HasGenus S g)
    {B : Finset S} (hex : ¬ IsExceptionalType g B.card 0)
    (hB : f.postsingularSet = (B : Set S)) (hf : Continuous f.map)
    (ho : IsOpenMap f.map) {K : ℝ} (hK : 1 ≤ K)
    (hqc : IsLocallyKQCOn K f.totalize (regDomain f (B : Set S)))
    (hd : ∀ x ∈ (f.source : Set S), ∀ᶠ z in 𝓝[≠] x, f.totalize z ≠ f.totalize x) :
    PullbackHyp (B : Set S) f := by
  apply PullbackHyp.of_nonexceptional hg hex hf ho
  · simpa only [← hB] using f.singularValues_subset_postsingularSet
  · intro x hx
    change (x : S) ∈ (B : Set S) at hx
    change f.map x ∈ (B : Set S)
    rw [← hB] at hx ⊢
    exact f.map_mem_postsingularSet x hx
  · exact ⟨K, hK, hqc⟩
  · intro x hx _
    exact eventually_regDomain_of_discrete_fibres hf B hx (hd x hx)

end Thurston

