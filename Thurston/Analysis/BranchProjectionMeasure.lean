module

public import Thurston.Analysis.LiftedQuadraticPhase
public import Thurston.Analysis.QuadAreaSignedIntegral

@[expose] public section

/-! # Intrinsic signed projection on a measurable part of one inverse branch -/

open Set Filter Topology Function MeasureTheory LiZhongQC
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

variable {Y X : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
  [SecondCountableTopology Y] [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y]
  [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

/-- A subset of a chart source is measurable as soon as its chart image is
measurable. -/
theorem measurableSet_of_measurable_chartImage (y : Y) {W : Set Y}
    (hW : W ⊆ (chartAt ℂ y).source) (hm : MeasurableSet (chartAt ℂ y '' W)) :
    MeasurableSet W := by
  classical
  let e := chartAt ℂ y
  let E := e.source.piecewise e (fun _ => (0 : ℂ))
  have hE : Measurable E := e.continuousOn.measurable_piecewise continuousOn_const e.open_source.measurableSet
  have he : W = e.source ∩ E ⁻¹' (e '' W) := by
    ext v
    constructor
    · intro hv
      refine ⟨hW hv, ?_⟩
      change E v ∈ e '' W
      have hEv : E v = e v := piecewise_eq_of_mem _ _ _ (hW hv)
      rw [hEv]
      exact mem_image_of_mem e hv
    · rintro ⟨hv, hw⟩
      change E v ∈ e '' W at hw
      have hEv : E v = e v := piecewise_eq_of_mem _ _ _ hv
      rw [hEv] at hw
      obtain ⟨u, hu, eq⟩ := hw
      exact (e.injOn (hW hu) hv eq) ▸ hu
  rw [he]
  exact e.open_source.measurableSet.inter (hE hm)

/-- Patch the signed projection integral across a countable
source chart partition once the change of variables is known locally. -/
theorem setIntegral_branchProjection_eq_intrinsic_of_chart_integrals {q : X → ℂ → ℂ}
    {r : Y → ℂ → ℂ} (hr : IsHolQuadDiff r) {G : Y → X}
    {V : Set Y} {b : ℂ → Y} {D W : Set ℂ} (hD : IsOpen D)
    (hW : MeasurableSet W) (hWD : W ⊆ D)
    (hb : ∀ z ∈ D, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) b z)
    (hbV : MapsTo b D V) (hG : ∀ y ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G y)
    (hbi : InjOn b D) (L : ℂ → ℝ)
    (hLocal : ∀ (y : Y) (Z : Set ℂ), MeasurableSet Z → Z ⊆ D →
      Z ⊆ b ⁻¹' (chartAt ℂ y).source →
      (∫ z in Z, L z) = ∫ w in (fun z => chartAt ℂ y (b z)) '' Z,
        quadraticProjection (liftQD q G y w) (r y w))
    (hPm : Measurable (liftedQuadraticPhase q r G V))
    (hPi : Integrable (liftedQuadraticPhase q r G V) (quadAreaMeasure r))
    (hLi : IntegrableOn L W) :
    MeasurableSet (b '' W) ∧
      (∫ z in W, L z) = ∫ y in b '' W, liftedQuadraticPhase q r G V y ∂quadAreaMeasure r := by
  classical
  obtain ⟨y, P, hP, -⟩ := s82cmp_exists_chartPartition (fun y : Y => (chartAt ℂ y).source)
    (fun y => (chartAt ℂ y).open_source) (fun y => mem_chart_source ℂ y) (fun _ => subset_rfl)
  let F := liftedQuadraticPhase q r G V
  let ϕ := D.piecewise b (fun _ => b 0)
  have hϕ : Measurable ϕ := (show ContinuousOn b D from fun z hz =>
    (hb z hz).continuousAt.continuousWithinAt).measurable_piecewise continuousOn_const hD.measurableSet
  let W' (i : ℕ) := W ∩ b ⁻¹' P i
  have hPms i : MeasurableSet (P i) := measurableSet_of_measurable_chartImage _ (hP.1 i).1 (hP.1 i).2
  have hm i : MeasurableSet (W' i) := by
    have he : W' i = W ∩ ϕ ⁻¹' P i := by
      ext z
      have hϕe (hz : z ∈ W) : ϕ z = b z := piecewise_eq_of_mem _ _ _ (hWD hz)
      constructor
      · rintro ⟨hz, he⟩
        refine ⟨hz, ?_⟩
        change ϕ z ∈ P i
        rw [hϕe hz]
        exact he
      · rintro ⟨hz, he⟩
        refine ⟨hz, ?_⟩
        change ϕ z ∈ P i at he
        rw [hϕe hz] at he
        exact he
    rw [he]
    exact hW.inter (hϕ (hPms i))
  have hU : (⋃ i, W' i) = W := by
    simp only [W', ← inter_iUnion, ← preimage_iUnion, hP.2.2, preimage_univ, inter_univ]
  have hd : Pairwise (Disjoint on W') := fun i j hij =>
    ((hP.2.1 hij).preimage b).mono inter_subset_right inter_subset_right
  have hUs : (⋃ i, b '' W' i) = b '' W := by rw [← image_iUnion, hU]
  have hds : Pairwise (Disjoint on fun i => b '' W' i) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, he⟩
    have hx := hbi (hWD hw.1) (hWD hz.1) he
    exact Set.disjoint_left.1 (hd hij) hz (hx ▸ hw)
  have hs i : b '' W' i ⊆ (chartAt ℂ (y i)).source := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hP.1 i).1 hz.2
  have hmc i : MeasurableSet ((fun z => chartAt ℂ (y i) (b z)) '' W' i) := by
    apply (hm i).image_of_continuousOn_injOn
    · exact (chartAt ℂ (y i)).continuousOn.comp
        (fun z hz => (hb z (hWD hz.1)).continuousAt.continuousWithinAt)
        (fun z hz => (hP.1 i).1 hz.2)
    · intro z hz w hw he
      exact hbi (hWD hz.1) (hWD hw.1) ((chartAt ℂ (y i)).injOn ((hP.1 i).1 hz.2) ((hP.1 i).1 hw.2) he)
  have hms i : MeasurableSet (b '' W' i) := measurableSet_of_measurable_chartImage (y i) (hs i)
    (by rw [image_image]; exact hmc i)
  refine ⟨hUs ▸ MeasurableSet.iUnion hms, ?_⟩
  have hL : (∫ z in W, L z) = ∑' i, ∫ z in W' i, L z := by
    rw [← integral_iUnion hm hd (hU.symm ▸ hLi), hU]
  have hF : (∫ v in b '' W, F v ∂quadAreaMeasure r) =
      ∑' i, ∫ v in b '' W' i, F v ∂quadAreaMeasure r := by
    rw [← integral_iUnion hms hds hPi.integrableOn, hUs]
  change (∫ z in W, L z) = ∫ v in b '' W, F v ∂quadAreaMeasure r
  rw [hL, hF]
  refine tsum_congr fun i => ?_
  have hlocal := hLocal (y i) (W' i) (hm i) (fun _ hz => hWD hz.1)
    (fun _ hz => (hP.1 i).1 hz.2)
  rw [hlocal, setIntegral_quadAreaMeasure_eq_in_chart hr (y i) (hms i) (hs i) hPm, image_image]
  apply setIntegral_congr_fun (hmc i)
  · rintro z ⟨u, hu, rfl⟩
    let v := b u
    let e := chartAt ℂ (y i)
    have hv : v ∈ e.source := (hP.1 i).1 hu.2
    change quadraticProjection (liftQD q G (y i) (e v)) (r (y i) (e v)) =
      ‖r (y i) (e v)‖ * F (e.symm (e v))
    rw [e.left_inv hv]
    have hvV : v ∈ V := hbV (hWD hu.1)
    have hphase : F v = _ := liftedQuadraticPhase_in_chart (q := q) hr (y i) hvV hv (hG v hvV)
    rw [hphase]
    by_cases hr₀ : r (y i) (e v) = 0
    · simp [hr₀, quadraticProjection]
    · dsimp only [e] at hr₀ ⊢
      rw [quadraticPhase, mul_div_assoc', mul_div_cancel_left₀ _ (norm_ne_zero_iff.2 hr₀)]

/-- Moving to the actual inverse sheet preserves the signed projection
integral, expressed intrinsically using the original quadratic area. -/
theorem setIntegral_branchProjection_eq_intrinsic {q : X → ℂ → ℂ}
    (hq : IsHolQuadDiff q) {r : Y → ℂ → ℂ} (hr : IsHolQuadDiff r) {G : Y → X}
    {V : Set Y} (a : X) {b : ℂ → Y} {D W : Set ℂ} (hD : IsOpen D)
    (hDa : D ⊆ (chartAt ℂ a).target) (hW : MeasurableSet W) (hWD : W ⊆ D)
    (hb : ∀ z ∈ D, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) b z)
    (hbV : MapsTo b D V) (hG : ∀ y ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G y)
    (hproj : EqOn (G ∘ b) (chartAt ℂ a).symm D) (hbi : InjOn b D)
    (hPm : Measurable (liftedQuadraticPhase q r G V))
    (hPi : Integrable (liftedQuadraticPhase q r G V) (quadAreaMeasure r))
    (hbi' : IntegrableOn (fun z => quadraticProjection (q a z) (pbQD r b z z)) W) :
    MeasurableSet (b '' W) ∧
      (∫ z in W, quadraticProjection (q a z) (pbQD r b z z)) =
        ∫ y in b '' W, liftedQuadraticPhase q r G V y ∂quadAreaMeasure r := by
  apply setIntegral_branchProjection_eq_intrinsic_of_chart_integrals hr hD hW hWD hb hbV hG hbi
    (fun z => quadraticProjection (q a z) (pbQD r b z z)) _ hPm hPi hbi'
  intro y Z hZ hZD hy
  exact setIntegral_quadraticProjection_inverseBranch_in_chart hq hr a hD hDa
    hZ hZD hb (fun z hz => hG _ (hbV hz)) hproj hbi y hy


/-- Signed angular projection on a buffered holomorphic target
parametrisation is exactly the intrinsic signed integral on its sheet. -/
theorem setIntegral_branchProjection_eq_intrinsic_of_parametrisation {q : X → ℂ → ℂ}
    (hq : IsHolQuadDiff q) {r : Y → ℂ → ℂ} (hr : IsHolQuadDiff r) {G : Y → X}
    {V : Set Y} {b : ℂ → Y} {e : ℂ → X} {D W : Set ℂ} (hD : IsOpen D)
    (hW : MeasurableSet W) (hWD : W ⊆ D)
    (hb : ∀ z ∈ D, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) b z)
    (hbV : MapsTo b D V) (hG : ∀ y ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G y)
    (hproj : EqOn (G ∘ b) e D) (hbi : InjOn b D)
    (hPm : Measurable (liftedQuadraticPhase q r G V))
    (hPi : Integrable (liftedQuadraticPhase q r G V) (quadAreaMeasure r))
    (hLi : IntegrableOn (fun z => quadraticProjection (pbQD q e z z) (pbQD r b z z)) W) :
    MeasurableSet (b '' W) ∧
      (∫ z in W, quadraticProjection (pbQD q e z z) (pbQD r b z z)) =
        ∫ y in b '' W, liftedQuadraticPhase q r G V y ∂quadAreaMeasure r := by
  apply setIntegral_branchProjection_eq_intrinsic_of_chart_integrals hr hD hW hWD hb hbV hG hbi
    (fun z => quadraticProjection (pbQD q e z z) (pbQD r b z z)) _ hPm hPi hLi
  intro y Z hZ hZD hy
  let B (z : ℂ) := chartAt ℂ y (b z)
  have hBd (z : ℂ) (hz : z ∈ Z) : DifferentiableAt ℂ B z :=
    ((mdifferentiableAt_atlas (chart_mem_atlas ℂ y) (hy hz)).comp z (hb z (hZD hz))).differentiableAt
  have hBi : InjOn B Z := fun z hz w hw eq =>
    hbi (hZD hz) (hZD hw) ((chartAt ℂ y).injOn (hy hz) (hy hw) eq)
  calc
    _ = ∫ z in Z, quadraticProjection (liftQD q G y (B z) * deriv B z ^ 2)
        (r y (B z) * deriv B z ^ 2) := by
      apply setIntegral_congr_fun hZ
      intro z hz
      dsimp only
      rw [quadraticProjection_mul, norm_pow]
      exact quadraticProjection_inverse_parametrisation hq hr (hb z (hZD hz)) (hG _ (hbV (hZD hz)))
        (Filter.eventuallyEq_of_mem (hD.mem_nhds (hZD hz)) hproj) y (hy hz)
    _ = _ := setIntegral_quadraticProjection_pullback hZ hBd hBi (liftQD q G y) (r y)


end Thurston
