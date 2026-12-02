module

public import Thurston.Challenge.ClassicalInputs
public import Thurston.Topology.SerialBridge
public import Thurston.Analysis.QuadAreaInChart

@[expose] public section

open Set Filter Function Topology TopologicalSpace LiZhongQC
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace TranscendentalThurston

universe u
variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- Restrict the preferred chart coefficients to the open surface
and extend them by zero off each restricted chart. -/
def restrictDifferential (V : Opens X) (q : X → ℂ → ℂ) : V → ℂ → ℂ :=
  fun a => (chartAt ℂ a).target.indicator (q a)

theorem chartTarget_subset_ambient (V : Opens X) (a : V) :
    (chartAt ℂ a).target ⊆ (chartAt ℂ (a : X)).target ∩ (chartAt ℂ (a : X)).symm ⁻¹' V.carrier := by
  intro z hz
  obtain ⟨h₁, h₂⟩ := (s32w_opens_chart_facts V a).1 z hz
  refine ⟨h₁, ?_⟩
  change (chartAt ℂ (a : X)).symm z ∈ V.carrier
  rw [← h₂]
  exact ((chartAt ℂ a).symm z).2

/-- The restricted chart transitions agree with the ambient transitions
in a neighbourhood of each interior point. -/
theorem chartTransition_restrict_deriv (V : Opens X) (a b : V) {z : ℂ}
    (hz : z ∈ (chartAt ℂ a).target) :
    deriv (chartTransition b a) z =
      deriv (chartAt ℂ (b : X) ∘ (chartAt ℂ (a : X)).symm) z := by
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [(chartAt ℂ a).open_target.mem_nhds hz] with w hw
  change chartAt ℂ b ((chartAt ℂ a).symm w) =
    chartAt ℂ (b : X) ((chartAt ℂ (a : X)).symm w)
  rw [(s32w_opens_chart_facts V b).2.1,
    ((s32w_opens_chart_facts V a).1 w hw).2]

/-- Public holomorphic quadratic coefficients restrict to a native
holomorphic quadratic differential on the punctured surface. -/
theorem isHolQuadDiff_restrictDifferential (V : Opens X) {q : X → ℂ → ℂ}
    (hq : IsHolomorphicDifferential 2 V.carrier q) :
    IsHolQuadDiff (restrictDifferential V q) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro a z hz
    exact indicator_of_notMem hz _
  · intro b a z hz hb
    let x := (chartAt ℂ a).symm z
    have hxa : (x : X) ∈ (chartAt ℂ (a : X)).source := by
      have h := (chartAt ℂ a).map_target hz
      rwa [(s32w_opens_chart_facts V a).2.2] at h
    have hxb : (x : X) ∈ (chartAt ℂ (b : X)).source := by
      rwa [(s32w_opens_chart_facts V b).2.2] at hb
    have hz' : chartTransition b a z ∈ (chartAt ℂ b).target :=
      (chartAt ℂ b).map_source hb
    have haRead : chartAt ℂ (a : X) (x : X) = z := by
      rw [← (s32w_opens_chart_facts V a).2.1]
      exact (chartAt ℂ a).right_inv hz
    have hbRead : chartTransition b a z = chartAt ℂ (b : X) (x : X) :=
      (s32w_opens_chart_facts V b).2.1 x
    have hTrans := hq.2 (a : X) (b : X) (x : X) x.2 hxa hxb
    rw [haRead] at hTrans
    change (chartAt ℂ a).target.indicator (q a) z =
      (chartAt ℂ b).target.indicator (q b) (chartTransition b a z) *
      deriv (chartTransition b a) z ^ (2 : ℤ) *
      (starRingEnd ℂ) (deriv (chartTransition b a) z) ^ (0 : ℤ)
    rw [indicator_of_mem hz, indicator_of_mem hz', hbRead, chartTransition_restrict_deriv V a b hz]
    rw [zpow_zero, mul_one, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast]
    exact hTrans
  · intro a
    apply (((hq.1 (a : X)).1).mono (chartTarget_subset_ambient V a)).congr
    intro z hz
    exact indicator_of_mem hz _

end TranscendentalThurston


