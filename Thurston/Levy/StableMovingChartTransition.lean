module

public import Thurston.Levy.PlacedSectionOverlap
public import Thurston.Levy.StableConformalPlacements

@[expose] public section

/-! # Actual transition laws on the moving charts of the limiting cover -/

open Set Filter Function Metric Topology LiZhongQC
open scoped Manifold ContDiff
noncomputable section
namespace Thurston

/-- The fixed-point sheet overlap test supplies the coefficient law
at a moving holomorphic overlap. Injectivity of the common marking
placement identifies its two moving reference points. -/
theorem StableConformalPlacements.eventually_coefficient_change_of_placed_sheets
    {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
    {X Y : ℕ → Type*} [∀ n, TopologicalSpace (X n)] [∀ n, ChartedSpace ℂ (X n)]
    [∀ n, TopologicalSpace (Y n)] [∀ n, ChartedSpace ℂ (Y n)]
    [∀ n, IsManifold 𝓘(ℂ) ω (Y n)]
    {b : B} (E : StableConformalPlacements (X := X) b)
    (p : (n : ℕ) → Y n → X n) (hp : ∀ n, IsCoveringMap (p n))
    (q : (n : ℕ) → Y n → ℂ → ℂ) (hq : ∀ n, IsHolQuadDiff (q n))
    (a d x : B) {r s : ℝ} (hr : r < E.radius a) (hs : s < E.radius d)
    {U V O : Set B} (hO : IsOpen O) [PathConnectedSpace O]
    (hOU : O ⊆ U) (hOV : O ⊆ V) (hx : x ∈ O)
    (hxS : x ∈ (chartAt ℂ a).source)
    (S : (n : ℕ) → C(U, Y n)) (T : (n : ℕ) → C(V, Y n))
    (hST : ∀ᶠ n in atTop, ∃ (hu : U ⊆ E.core n) (hv : V ⊆ E.core n),
      (∀ z : U, p n (S n z) = E.place n ⟨z, hu z.2⟩) ∧
      (∀ z : V, p n (T n z) = E.place n ⟨z, hv z.2⟩) ∧
      S n ⟨x, hOU hx⟩ = T n ⟨x, hOV hx⟩)
    (C D : (n : ℕ) → ℂ → Y n)
    (hC : ∀ᶠ n in atTop, ∃ h : MapsTo (E.coordinate n a) (ball (chartAt ℂ a a) r) U,
      ∀ z (hz : z ∈ ball (chartAt ℂ a a) r),
        C n z = S n ⟨E.coordinate n a z, h hz⟩ ∧
        p n (C n z) = E.chart n a z ∧ MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (C n) z)
    (hD : ∀ᶠ n in atTop, ∃ h : MapsTo (E.coordinate n d) (ball (chartAt ℂ d d) s) V,
      ∀ z (hz : z ∈ ball (chartAt ℂ d d) s),
        D n z = T n ⟨E.coordinate n d z, h hz⟩ ∧
        p n (D n z) = E.chart n d z ∧ MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (D n) z)
    (τ : ℕ → ℂ → ℂ) {W : Set ℂ} (hW : IsOpen W)
    (hw : chartAt ℂ a x ∈ W) (hxr : chartAt ℂ a x ∈ ball (chartAt ℂ a a) r)
    (hτ : ∀ᶠ n in atTop,
      DifferentiableOn ℂ (τ n) W ∧ τ n (chartAt ℂ a x) ∈ ball (chartAt ℂ d d) s ∧
      EqOn (E.chart n a) (E.chart n d ∘ τ n) W) :
    ∀ᶠ n in atTop,
      let w := chartAt ℂ a x
      pbQD (q n) (C n) w w = pbQD (q n) (D n) (τ n w) (τ n w) * deriv (τ n) w ^ 2 := by
  let w := chartAt ℂ a x
  let Ka := closedBall (chartAt ℂ a a) r
  let Kd := closedBall (chartAt ℂ d d) s
  have ha : Ka ⊆ ball (chartAt ℂ a a) (E.radius a) := closedBall_subset_ball hr
  have hd : Kd ⊆ ball (chartAt ℂ d d) (E.radius d) := closedBall_subset_ball hs
  have hwO : (chartAt ℂ a).symm '' ({w} : Set ℂ) ⊆ O := by
    rintro _ ⟨z, hz, rfl⟩
    obtain rfl : z = w := hz
    change (chartAt ℂ a).symm (chartAt ℂ a x) ∈ O
    rwa [(chartAt ℂ a).left_inv hxS]
  have hwE : ({w} : Set ℂ) ⊆ ball (chartAt ℂ a a) (E.radius a) :=
    singleton_subset_iff.2 (ha (ball_subset_closedBall hxr))
  filter_upwards [hST, hC, hD, hτ, E.injective,
    E.coordinate_eq a Ka (isCompact_closedBall _ _) ha,
    E.coordinate_eq d Kd (isCompact_closedBall _ _) hd,
    E.eventually_coordinate_mem_open a isCompact_singleton hwE hO hwO]
    with n hst hc hd' ht hi hea hed hwo
  obtain ⟨hu, hv, hS, hT, he⟩ := hst
  obtain ⟨hCa, hc⟩ := hc
  obtain ⟨hDd, hd'⟩ := hd'
  obtain ⟨htD, htd, htEq⟩ := ht
  obtain ⟨hKa, hea⟩ := hea
  obtain ⟨hKd, hed⟩ := hed
  have h0 : E.coordinate n a w ∈ O := (hwo (mem_singleton w)).1
  have heq : E.coordinate n a w = E.coordinate n d (τ n w) := by
    have h : E.place n ⟨E.coordinate n a w, hKa (ball_subset_closedBall hxr)⟩ =
        E.place n ⟨E.coordinate n d (τ n w), hKd (ball_subset_closedBall htd)⟩ :=
      (hea w (ball_subset_closedBall hxr)).trans
        ((htEq hw).trans (hed (τ n w) (ball_subset_closedBall htd)).symm)
    exact congrArg Subtype.val (hi h)
  have htD' := htD.differentiableAt (hW.mem_nhds hw)
  have hπ : p n ∘ C n =ᶠ[𝓝 w] p n ∘ D n ∘ τ n := by
    filter_upwards [hW.mem_nhds hw, isOpen_ball.mem_nhds hxr,
      htD'.continuousAt.eventually (isOpen_ball.mem_nhds htd)] with z hz hzC hzD
    exact (hc z hzC).2.1.trans ((htEq hz).trans ((hd' (τ n z) hzD).2.1).symm)
  let c : Path (⟨x, hx⟩ : O) (⟨E.coordinate n a w, h0⟩ : O) := PathConnectedSpace.somePath _ _
  apply coefficient_change_of_placed_sections (hp n) (E.place n) hu hv (S n) (T n)
    hS hT hOU hOV c he (hq n) (hc w hxr).2.2.continuousAt (hd' _ htd).2.2 htD' hπ
  · exact (hc w hxr).1
  · exact (hd' _ htd).1.trans (congrArg (T n) (Subtype.ext heq.symm))

end Thurston
