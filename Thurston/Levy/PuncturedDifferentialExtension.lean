module

public import Thurston.Levy.FiniteAreaPunctureOrder
public import Thurston.Analysis.BranchProjectionTransport
public import Thurston.Cylinder.CompMapU

@[expose] public section

/-! # Extension of finite-area differentials across a finite set of punctures -/

open Set Filter Function Metric Topology MeasureTheory LiZhongQC
open scoped ContDiff Manifold ENNReal
noncomputable section
namespace Thurston

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X]

/-- The inverse of the open inclusion, with its values away from the open
set filled by a fixed point. -/
def openInclusionInverse (U : TopologicalSpace.Opens X) (x₀ : U) (x : X) : U := by
  classical
  exact if hx : x ∈ U then ⟨x, hx⟩ else x₀

omit [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] in
theorem openInclusionInverse_val {U : TopologicalSpace.Opens X} (x₀ : U) {x : X} (hx : x ∈ U) :
    (openInclusionInverse U x₀ x : X) = x := by
  simp [openInclusionInverse, hx]

theorem openInclusionInverse_holomorphic {U : TopologicalSpace.Opens X} (x₀ : U) {x : X} (hx : x ∈ U) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (openInclusionInverse U x₀) x := by
  apply mdifferentiableAt_of_val'
  refine mdifferentiableAt_id.congr_of_eventuallyEq ?_
  filter_upwards [U.isOpen.mem_nhds hx] with y hy
  exact openInclusionInverse_val x₀ hy

/-- Coefficients of the extension in ambient charts. A value at a
puncture plays no role in its meromorphic germ. -/
def extendPuncturedQD {U : TopologicalSpace.Opens X} (x₀ : U) (q : U → ℂ → ℂ) (a : X) (z : ℂ) : ℂ := by
  classical
  exact if z ∈ (chartAt ℂ a).target ∧ (chartAt ℂ a).symm z ∈ U then
    liftQD q (openInclusionInverse U x₀) a z else 0

theorem extendPuncturedQD_chart {U : TopologicalSpace.Opens X} (x₀ : U) {q : U → ℂ → ℂ}
    (hq : IsHolQuadDiff q) (a : X) {z : ℂ} (hz : z ∈ (chartAt ℂ a).target)
    (hU : (chartAt ℂ a).symm z ∈ U) :
    extendPuncturedQD x₀ q a z =
      pbQD q (openInclusionInverse U x₀ ∘ (chartAt ℂ a).symm) z z := by
  let e := chartAt ℂ a
  have hb : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e.symm z := mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ a) hz
  have h := pbQD_diagonal_comp_eq_liftQD hq hb (openInclusionInverse_holomorphic x₀ hU)
    a (e.map_target hz)
  have hId : (fun u => e (e.symm u)) =ᶠ[𝓝 z] id := by
    filter_upwards [e.open_target.mem_nhds hz] with u hu
    exact e.right_inv hu
  change pbQD q (openInclusionInverse U x₀ ∘ e.symm) z z =
    liftQD q (openInclusionInverse U x₀) a (e (e.symm z)) *
      deriv (fun u => e (e.symm u)) z ^ 2 at h
  simpa [extendPuncturedQD, hz, hU, e.right_inv hz, hId.deriv_eq, deriv_id] using h.symm

theorem extendPuncturedQD_isDiffFamily {U : TopologicalSpace.Opens X} (x₀ : U) (q : U → ℂ → ℂ) :
    IsDiffFamily 2 0 (extendPuncturedQD x₀ q) := by
  refine ⟨fun a z hz => by simp [extendPuncturedQD, hz], ?_⟩
  intro a b z hz hab
  have hτ := (chartAt ℂ a).map_source hab
  have he := (chartAt ℂ a).left_inv hab
  change chartTransition a b z ∈ (chartAt ℂ a).target at hτ
  change (chartAt ℂ a).symm (chartTransition a b z) = (chartAt ℂ b).symm z at he
  by_cases hU : (chartAt ℂ b).symm z ∈ U
  · simpa [extendPuncturedQD, hz, hτ, he, hU] using
      liftQD_law (q := q) hz hab (openInclusionInverse_holomorphic x₀ hU)
  · simp [extendPuncturedQD, hz, hτ, he, hU]

theorem extendPuncturedQD_analytic {U : TopologicalSpace.Opens X} (x₀ : U) {q : U → ℂ → ℂ}
    (hq : IsHolQuadDiff q) (a : X) {z : ℂ} (hz : z ∈ (chartAt ℂ a).target)
    (hU : (chartAt ℂ a).symm z ∈ U) : AnalyticAt ℂ (extendPuncturedQD x₀ q a) z := by
  let e := chartAt ℂ a
  let W := e.target ∩ e.symm ⁻¹' (U : Set X)
  have hW : IsOpen W := e.isOpen_inter_preimage_symm U.isOpen
  have h := differentiableOn_pbQD_diagonal hq hW (e := openInclusionInverse U x₀ ∘ e.symm)
    (fun w hw => (openInclusionInverse_holomorphic x₀ hw.2).comp _
      (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ a) hw.1))
  exact (h.congr (fun _ hw => extendPuncturedQD_chart x₀ hq a hw.1 hw.2)).analyticAt
    (hW.mem_nhds ⟨hz, hU⟩)

variable [SecondCountableTopology X]

/-- Finite total area gives the simple-pole extension at an isolated
puncture of the ambient surface. -/
theorem extendPuncturedQD_order_at_isolated_puncture {U : TopologicalSpace.Opens X} (x₀ : U)
    [MeasurableSpace U] [BorelSpace U] {q : U → ℂ → ℂ} (hq : IsHolQuadDiff q)
    (hfin : quadDiffNorm q ≠ ⊤) (a : X) (hO : IsOpen ((U : Set X) ∪ {a})) :
    MeromorphicAt (extendPuncturedQD x₀ q a) (chartAt ℂ a a) ∧
      ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (extendPuncturedQD x₀ q a) (chartAt ℂ a a) := by
  let : Nonempty U := ⟨x₀⟩
  let e := chartAt ℂ a
  let p := e a
  let W := e.target ∩ e.symm ⁻¹' ((U : Set X) ∪ {a})
  have hp : p ∈ e.target := e.map_source (mem_chart_source ℂ a)
  have hW : IsOpen W := e.isOpen_inter_preimage_symm hO
  have hpW : p ∈ W := ⟨hp, by change e.symm (e a) ∈ ((U : Set X) ∪ {a}); rw [e.left_inv (mem_chart_source ℂ a)]; exact Or.inr rfl⟩
  obtain ⟨R, hR, hRW⟩ := Metric.isOpen_iff.mp hW p hpW
  let D := ball p R \ {p}
  let b := openInclusionInverse U x₀ ∘ e.symm
  have hbU (z : ℂ) (hz : z ∈ D) : e.symm z ∈ U := by
    have hw : z ∈ W := hRW hz.1
    rcases hw.2 with h | h
    · exact h
    · have ha : e.symm z = a := h
      have heq := e.right_inv hw.1
      rw [ha] at heq
      exact (hz.2 heq.symm).elim
  have hb (z : ℂ) (hz : z ∈ D) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) b z :=
    (openInclusionInverse_holomorphic x₀ (hbU z hz)).comp _
      (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ a) (hRW hz.1).1)
  have hbi : InjOn b D := by
    intro z hz w hw h
    have he := congrArg Subtype.val h
    change (openInclusionInverse U x₀ (e.symm z) : X) =
      (openInclusionInverse U x₀ (e.symm w) : X) at he
    rw [openInclusionInverse_val x₀ (hbU z hz), openInclusionInverse_val x₀ (hbU w hw)] at he
    exact e.symm.injOn (hRW hz.1).1 (hRW hw.1).1 he
  obtain ⟨hm, hord⟩ := meromorphic_order_of_finite_area_puncture_chart_at hq hfin hR hb hbi
  have hEq : extendPuncturedQD x₀ q a =ᶠ[𝓝[≠] p] fun z => pbQD q b z z := by
    filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self hR)),
      self_mem_nhdsWithin] with z hz hn
    exact extendPuncturedQD_chart x₀ hq a (hRW hz).1 (hbU z ⟨hz, hn⟩)
  exact ⟨hm.congr hEq.symm, (meromorphicOrderAt_congr hEq).symm ▸ hord⟩

/-- On a compactification with finitely many missing points, a
finite-area differential has no other poles and only simple poles. -/
theorem extendPuncturedQD_orders {U : TopologicalSpace.Opens X} (x₀ : U)
    [MeasurableSpace U] [BorelSpace U] (hU : (U : Set X)ᶜ.Finite)
    {q : U → ℂ → ℂ} (hq : IsHolQuadDiff q) (hfin : quadDiffNorm q ≠ ⊤) (a : X) :
    MeromorphicAt (extendPuncturedQD x₀ q a) (chartAt ℂ a a) ∧
      ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (extendPuncturedQD x₀ q a) (chartAt ℂ a a) ∧
      (a ∈ U → 0 ≤ meromorphicOrderAt (extendPuncturedQD x₀ q a) (chartAt ℂ a a)) := by
  have hO : IsOpen ((U : Set X) ∪ {a}) := by
    rw [← isClosed_compl_iff, compl_union]
    exact (hU.inter_of_left _).isClosed
  obtain ⟨hm, ho⟩ := extendPuncturedQD_order_at_isolated_puncture x₀ hq hfin a hO
  exact ⟨hm, ho, fun ha =>
    (extendPuncturedQD_analytic x₀ hq a ((chartAt ℂ a).map_source (mem_chart_source ℂ a))
      (by rwa [(chartAt ℂ a).left_inv (mem_chart_source ℂ a)])).meromorphicOrderAt_nonneg⟩

end Thurston
