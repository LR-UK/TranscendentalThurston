module

public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-! # Conformal coordinate placements on the smooth part of a stable limit -/

open Set Filter Function Metric Topology
open scoped Manifold ContDiff
noncomputable section
namespace Thurston

variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)] [∀ n, ChartedSpace ℂ (X n)]

/-- The classical smooth-locus placement data from stable
degeneration. The moving holomorphic coordinate is compared to its
reference coordinate via the same compact marking embedding used
by the closed-lift tests. -/
structure StableConformalPlacements (b : B) where
  core : ℕ → Set B
  exhausts : ∀ K : Set B, IsCompact K → ∀ᶠ n in atTop, K ⊆ core n
  base_mem : ∀ n, b ∈ core n
  place : (n : ℕ) → C(core n, X n)
  injective : ∀ᶠ n in atTop, Injective (place n)
  radius : B → ℝ
  radius_pos : ∀ a, 0 < radius a
  radius_chart : ∀ a, closedBall (chartAt ℂ a a) (radius a) ⊆ (chartAt ℂ a).target
  chart : (n : ℕ) → B → ℂ → X n
  holomorphic : ∀ a, ∀ᶠ n in atTop, ∀ z ∈ ball (chartAt ℂ a a) (radius a),
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (chart n a) z
  chart_injective : ∀ a, ∀ᶠ n in atTop, InjOn (chart n a) (ball (chartAt ℂ a a) (radius a))
  coordinate : ℕ → B → ℂ → B
  coordinate_mem : ∀ a K, IsCompact K → K ⊆ ball (chartAt ℂ a a) (radius a) →
    ∀ᶠ n in atTop, ∀ z ∈ K, coordinate n a z ∈ core n ∩ (chartAt ℂ a).source
  coordinate_eq : ∀ a K, IsCompact K → K ⊆ ball (chartAt ℂ a a) (radius a) →
    ∀ᶠ n in atTop, ∃ h : MapsTo (coordinate n a) K (core n),
      ∀ z (hz : z ∈ K), place n ⟨coordinate n a z, h hz⟩ = chart n a z
  coordinate_continuous : ∀ a K, IsCompact K → K ⊆ ball (chartAt ℂ a a) (radius a) →
    ∀ᶠ n in atTop, ContinuousOn (coordinate n a) K
  coordinate_centre : ∀ a, ∀ᶠ n in atTop, coordinate n a (chartAt ℂ a a) = a
  coordinate_limit : ∀ a, TendstoLocallyUniformlyOn
    (fun n z => chartAt ℂ a (coordinate n a z)) id atTop (ball (chartAt ℂ a a) (radius a))

  transition : ∀ a a' x, x ∈ (chartAt ℂ a).source → x ∈ (chartAt ℂ a').source →
    chartAt ℂ a x ∈ ball (chartAt ℂ a a) (radius a) →
    chartAt ℂ a' x ∈ ball (chartAt ℂ a' a') (radius a') →
    ∃ (W : Set ℂ) (τn : ℕ → ℂ → ℂ), IsOpen W ∧ chartAt ℂ a' x ∈ W ∧
      W ⊆ ball (chartAt ℂ a' a') (radius a') ∧
      TendstoLocallyUniformlyOn τn ((chartAt ℂ a) ∘ (chartAt ℂ a').symm) atTop W ∧
      ∀ᶠ n in atTop, DifferentiableOn ℂ (τn n) W ∧
        MapsTo (τn n) W (ball (chartAt ℂ a a) (radius a)) ∧
        EqOn (chart n a') (chart n a ∘ τn n) W

/-- A compact conformal chart piece eventually lies over any
open neighbourhood of its reference image, in the same marking. -/
theorem StableConformalPlacements.eventually_coordinate_mem_open
    {b : B} (E : StableConformalPlacements (X := X) b) (a : B)
    {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ ball (chartAt ℂ a a) (E.radius a))
    {O : Set B} (hO : IsOpen O) (hKO : (chartAt ℂ a).symm '' K ⊆ O) :
    ∀ᶠ n in atTop, MapsTo (E.coordinate n a) K (O ∩ E.core n) := by
  let e := chartAt ℂ a
  let W := e '' (O ∩ e.source)
  have hWo : IsOpen W := e.isOpen_image_of_subset_source (hO.inter e.open_source) inter_subset_right
  have hKt : K ⊆ e.target := hKU.trans (ball_subset_closedBall.trans (E.radius_chart a))
  have hKW : K ⊆ W := by
    intro z hz
    exact ⟨e.symm z, ⟨hKO (mem_image_of_mem e.symm hz), e.map_target (hKt hz)⟩, e.right_inv (hKt hz)⟩
  obtain ⟨δ, hδ, hδW⟩ := hK.exists_cthickening_subset_open hWo hKW
  have hUnif := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1
    (E.coordinate_limit a) K hKU hK
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hUnif δ hδ, E.coordinate_mem a K hK hKU] with n hu hn
  intro z hz
  have hzK : e (E.coordinate n a z) ∈ cthickening δ K := by
    apply mem_cthickening_of_dist_le _ z δ K hz
    have hh := hu z hz
    change dist z (e (E.coordinate n a z)) < δ at hh
    rw [dist_comm] at hh
    exact hh.le
  obtain ⟨x, hx, hEq⟩ := hδW hzK
  have he : x = E.coordinate n a z := e.injOn hx.2 (hn z hz).2 hEq
  exact ⟨he ▸ hx.1, (hn z hz).1⟩

/-- The distinguished marked point is the centre of its moving
holomorphic chart. This makes the two choices of starting fibre agree. -/
theorem StableConformalPlacements.eventually_chart_at_marked_basepoint
    {b : B} (E : StableConformalPlacements (X := X) b) :
    ∀ᶠ n in atTop, E.chart n b (chartAt ℂ b b) = E.place n ⟨b, E.base_mem n⟩ := by
  let z := chartAt ℂ b b
  have hZ : ({z} : Set ℂ) ⊆ ball z (E.radius b) :=
    singleton_subset_iff.2 (mem_ball_self (E.radius_pos b))
  filter_upwards [E.coordinate_centre b, E.coordinate_eq b {z} isCompact_singleton hZ] with n h₁ h₂
  obtain ⟨h, hEq⟩ := h₂
  have hz : z ∈ ({z} : Set ℂ) := mem_singleton z
  have he : (⟨E.coordinate n b z, h hz⟩ : E.core n) = ⟨b, E.base_mem n⟩ := Subtype.ext h₁
  exact (hEq z hz).symm.trans (congrArg (E.place n) he)

/-- The holomorphic image of a compact chart piece lies in the
image of the chosen neighbourhood in the common marking placement. -/
theorem StableConformalPlacements.eventually_chart_image_subset_placed_neighbourhood
    {b : B} (E : StableConformalPlacements (X := X) b) (a : B)
    {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ ball (chartAt ℂ a a) (E.radius a))
    {O : Set B} (hO : IsOpen O) (hKO : (chartAt ℂ a).symm '' K ⊆ O) :
    ∀ᶠ n in atTop, E.chart n a '' K ⊆ E.place n '' (Subtype.val ⁻¹' O) := by
  filter_upwards [E.eventually_coordinate_mem_open a hK hKU hO hKO, E.coordinate_eq a K hK hKU]
    with n hn hn'
  obtain ⟨h, hEq⟩ := hn'
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨⟨E.coordinate n a z, h hz⟩, (hn hz).1, hEq z hz⟩

/-- Stable chart data restrict to every strictly increasing
subsequence with the same limiting component and charts. -/
def StableConformalPlacements.alongSubsequence
    {b : B} (E : StableConformalPlacements (X := X) b) (σ : ℕ → ℕ) (hσ : StrictMono σ) :
    StableConformalPlacements (X := fun n => X (σ n)) b where
  core n := E.core (σ n)
  exhausts K hK := hσ.tendsto_atTop.eventually (E.exhausts K hK)
  base_mem n := E.base_mem (σ n)
  place n := E.place (σ n)
  injective := hσ.tendsto_atTop.eventually E.injective
  radius := E.radius
  radius_pos := E.radius_pos
  radius_chart := E.radius_chart
  chart n := E.chart (σ n)
  holomorphic a := hσ.tendsto_atTop.eventually (E.holomorphic a)
  chart_injective a := hσ.tendsto_atTop.eventually (E.chart_injective a)
  coordinate n := E.coordinate (σ n)
  coordinate_mem a K hK hKU := hσ.tendsto_atTop.eventually (E.coordinate_mem a K hK hKU)
  coordinate_eq a K hK hKU := hσ.tendsto_atTop.eventually (E.coordinate_eq a K hK hKU)
  coordinate_continuous a K hK hKU := hσ.tendsto_atTop.eventually (E.coordinate_continuous a K hK hKU)
  coordinate_centre a := hσ.tendsto_atTop.eventually (E.coordinate_centre a)
  coordinate_limit a := by
    intro u hu z hz
    obtain ⟨V, hV, hUnif⟩ := E.coordinate_limit a u hu z hz
    exact ⟨V, hV, hσ.tendsto_atTop.eventually hUnif⟩
  transition a a' x ha ha' hx hx' := by
    obtain ⟨W, τ, hW, hz, hSub, hτ, h⟩ := E.transition a a' x ha ha' hx hx'
    refine ⟨W, fun n => τ (σ n), hW, hz, hSub, ?_, hσ.tendsto_atTop.eventually h⟩
    intro u hu z hz
    obtain ⟨V, hV, hUnif⟩ := hτ u hu z hz
    exact ⟨V, hV, hσ.tendsto_atTop.eventually hUnif⟩

/-- The basepoint can be moved to any point in each of the placed
compact domains. All conformal coordinates stay fixed. -/
def StableConformalPlacements.rebase
    {b b' : B} (E : StableConformalPlacements (X := X) b) (h : ∀ n, b' ∈ E.core n) :
    StableConformalPlacements (X := X) b' where
  core := E.core
  exhausts := E.exhausts
  base_mem := h
  place := E.place
  injective := E.injective
  radius := E.radius
  radius_pos := E.radius_pos
  radius_chart := E.radius_chart
  chart := E.chart
  holomorphic := E.holomorphic
  chart_injective := E.chart_injective
  coordinate := E.coordinate
  coordinate_mem := E.coordinate_mem
  coordinate_eq := E.coordinate_eq
  coordinate_continuous := E.coordinate_continuous
  coordinate_centre := E.coordinate_centre
  coordinate_limit := E.coordinate_limit
  transition := E.transition

end Thurston