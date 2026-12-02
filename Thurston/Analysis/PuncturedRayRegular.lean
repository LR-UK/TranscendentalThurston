module

public import Thurston.Analysis.PuncturedRayMaps
public import Mathlib.Analysis.Meromorphic.NormalForm

@[expose] public section

/-! # Regular domains of the normalised ray differentials -/

open Set Filter Topology LiZhongQC SurfaceDynamics
open scoped ContDiff Manifold

noncomputable section

namespace Thurston

/-- A Teichmüller marking carries the regular locus onto the regular locus.
Positive vanishing order is preserved, as well as regularity. -/
theorem isRegularPoint_teichmuller_iff {X Y : Type*}
    [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X] [ConnectedSpace X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] {φ : X ≃ₜ Y} {q : X → ℂ → ℂ}
    {r : Y → ℂ → ℂ} {K : ℝ} (h : IsTeichmullerMap φ q r K) (x : X) :
    IsRegularPoint r (φ x) ↔ IsRegularPoint q x := by
  refine ⟨?_, fun hx => (h.regular x hx).1⟩
  intro hy
  obtain ⟨m, ζ, Z, hZ⟩ := s26d_a_data_exists h.initial h.initial_ne x
  have hm := h.zero x m hZ.order
  have hAn : AnalyticAt ℂ (r (φ x)) (chartAt ℂ (φ x) (φ x)) :=
    (h.terminal.2 (φ x)).analyticAt
      ((chartAt ℂ (φ x)).open_target.mem_nhds ((chartAt ℂ (φ x)).map_source (mem_chart_source ℂ (φ x))))
  have hy' : r (φ x) (chartAt ℂ (φ x) (φ x)) ≠ 0 := hy
  have hzero := hAn.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.2 hy'
  unfold IsZeroOfOrder at hm
  rw [hzero] at hm
  exact hZ.regular_iff.2 (by exact_mod_cast hm.symm)

open LZBridge

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S]
  [CompactSpace S] [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  {f : LocalMap S} {A : Finset S}

/-- The punctured regular domain of the normalised ray differential is the
image of the original regular domain under the depth marking. -/
theorem punctured_regular_ray_mem_iff {M N : ℕ → MarkedStructure S} {k : ℕ}
    (p₀ : puncturedOpens ((M 0).markImage A)) (p₁ : puncturedOpens ((N 0).markImage A))
    {q : puncturedOpens ((M 0).markImage A) → ℂ → ℂ}
    {r : puncturedOpens ((N 0).markImage A) → ℂ → ℂ} {K : ℝ}
    (h : IsTeichmullerMap (((M 0).puncturedMarking A).symm.trans ((N 0).puncturedMarking A)) q r K)
    (v : puncturedOpens ((M k).markImage A)) :
    let ψ := ((M k).puncturedMarking A).symm.trans ((N k).puncturedMarking A)
    ((ψ v : (N k).carrier) ∈ compDomain f (A : Set S) N k ∧
      IsRegularPoint r (puncturedCompMap f N A k p₁ (ψ v))) ↔
    ((v : (M k).carrier) ∈ compDomain f (A : Set S) M k ∧
      IsRegularPoint q (puncturedCompMap f M A k p₀ v)) := by
  intro ψ
  haveI : ConnectedSpace (puncturedOpens ((M 0).markImage A)) :=
    LZBridge.connectedSpace_puncturedOpens ((M 0).markImage A)
  have hd := punctured_compDomain_mem_iff (f := f) M N k v
  have he (hv : (v : (M k).carrier) ∈ compDomain f (A : Set S) M k) :=
    puncturedCompMap_comp_markings (f := f) M N k p₀ p₁ v hv
  constructor
  · rintro ⟨hd', hr⟩
    have hv := hd.1 hd'
    rw [he hv] at hr
    exact ⟨hv, (isRegularPoint_teichmuller_iff h _).1 hr⟩
  · rintro ⟨hv, hq⟩
    refine ⟨hd.2 hv, ?_⟩
    rw [he hv]
    exact (isRegularPoint_teichmuller_iff h _).2 hq

end Thurston
