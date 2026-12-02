module

public import Thurston.Levy.StableCoverAtlas
public import Thurston.Levy.StablePlacedCollarTransition
public import Thurston.Levy.UniformMovingCoefficientChange
public import Thurston.Analysis.ParametrisedPullbackComposition

@[expose] public section

/-! # Convergence on a marked cap patch in an actual covering -/

open Set Filter Function Metric Topology LiZhongQC TauCeti TauCeti.UniversalCover
open scoped ContDiff Manifold
noncomputable section
namespace Thurston

/-- On a cap patch where the compact placement agrees with its
atlas section, the actual moving differential converges to the
limit in the fixed cap parameter. Holomorphy of the base placement
suffices for the exact moving transition. -/
theorem StableCoverAtlas.tendstoLocallyUniformlyOn_placed_cap_patch
    {B : Type*} [TopologicalSpace B] [T2Space B] [LocallyPathConnectedSpace B]
    [SemilocallySimplyConnectedSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ω B]
    {X Y : ℕ → Type*} [∀ n, TopologicalSpace (X n)] [∀ n, T2Space (X n)]
    [∀ n, ChartedSpace ℂ (X n)] [∀ n, IsManifold 𝓘(ℂ) ω (X n)]
    [∀ n, TopologicalSpace (Y n)] [∀ n, ChartedSpace ℂ (Y n)]
    [∀ n, IsManifold 𝓘(ℂ) ω (Y n)]
    {b : B} {H : Subgroup (FundamentalGroup B b)}
    {E : StableConformalPlacements (X := X) b} {p : (n : ℕ) → Y n → X n}
    (A : StableCoverAtlas E H p) (i : ℕ)
    (q : (n : ℕ) → Y n → ℂ → ℂ) (hq : ∀ n, IsHolQuadDiff (q n))
    (Q : SubgroupQuotient b H → ℂ → ℂ) (hQ : IsHolQuadDiff Q)
    (hLim : TendstoLocallyUniformlyOn
      (fun n z => pbQD (q n) (A.chart n i) z z) (Q (A.a i)) atTop (chartAt ℂ (A.a i) '' A.W i))
    {V : Set ℂ} (hV : IsOpen V) (f : ℂ → SubgroupQuotient b H)
    (hf : ∀ z ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f z) (hfW : MapsTo f V (A.W i))
    (g : (n : ℕ) → ℂ → Y n)
    {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) (hR : R < A.radius i)
    (hsmall : MapsTo (chartAt ℂ (A.a i) ∘ f) V (closedBall (chartAt ℂ (A.a i) (A.a i)) r))
    (hHol : ∀ᶠ n in atTop, ∀ z ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (p n ∘ g n) z)
    (hAgree : ∀ᶠ n in atTop, ∀ z (hz : z ∈ V),
      ∃ h : subgroupQuotientProj b H (f z) ∈ A.U i,
        g n z = A.placedSection n i ⟨subgroupQuotientProj b H (f z), h⟩) :
    TendstoLocallyUniformlyOn (fun n z => pbQD (q n) (g n) z z)
      (fun z => pbQD Q f z z) atTop V := by
  let G := subgroupQuotientProj b H
  let d := G (A.a i)
  let c := chartAt ℂ d d
  let U := ball c (A.radius i)
  let K := closedBall c R
  let τ := chartAt ℂ d ∘ G ∘ f
  have hc : chartAt ℂ (A.a i) (A.a i) = c := chartAt_limitingCover_apply _ _
  have hτ : τ = chartAt ℂ (A.a i) ∘ f := by
    funext z
    exact (chartAt_limitingCover_apply (A.a i) (f z)).symm
  have hMaps : MapsTo τ V (closedBall c r) := by rw [hτ, ← hc]; exact hsmall
  have hKU : K ⊆ U := closedBall_subset_ball hR
  have hProj : ∀ᶠ n in atTop, ∃ h : MapsTo (G ∘ f) V (E.core n),
      ∀ z (hz : z ∈ V), (p n ∘ g n) z = E.place n ⟨G (f z), h hz⟩ := by
    filter_upwards [A.placed_projection i, hAgree] with n ⟨hU, hSec⟩ hGr
    exact ⟨fun z hz => hU (hGr z hz).choose, fun z hz =>
      (congrArg (p n) (hGr z hz).choose_spec).trans (hSec _)⟩
  obtain ⟨τn, hτn, hτn'⟩ := E.exists_transition_from_placed_collar d hr hrR
    (hR.trans (A.radius_small i)) hV (G ∘ f) (fun n => p n ∘ g n)
    (fun z hz => by
      have h := A.chartW i (hfW hz)
      let F := (isCoveringMap_subgroupQuotientProj b H).isLocalHomeomorph
      rw [F.chartAt_chartedSpaceComap (H := ℂ) (A.a i), OpenPartialHomeomorph.trans_source] at h
      change subgroupQuotientProj b H (f z) ∈ (chartAt ℂ d).source
      rw [← congrFun (F.localInverseAt_symm (A.a i)) (f z)]
      exact h.2) hMaps hHol hProj
  have hglue : ∀ᶠ n in atTop, EqOn (g n) (A.chart n i ∘ τn n) V := by
    filter_upwards [hτn', A.placed_chart i, A.placed_projection i, E.injective, hAgree]
      with n ⟨_, hMap, hτeq⟩ ⟨hCord, hChart, _⟩ ⟨hIn, hSec⟩ hInj hAg z hz
    have hw := hKU (hMap hz)
    obtain ⟨hRef, hGr⟩ := hAg z hz
    have hp : p n (A.chart n i (τn n z)) = p n (g n z) :=
      ((hChart _ hw).2.1).trans (hτeq hz)
    have he := (congrArg (p n) (hChart _ hw).1).symm.trans (hp.trans (congrArg (p n) hGr))
    rw [hSec, hSec] at he
    have he' : (⟨E.coordinate n d (τn n z), hCord hw⟩ : A.U i) = ⟨G (f z), hRef⟩ :=
      Subtype.ext (congrArg (Subtype.val : E.core n → B) (hInj he))
    exact hGr.trans ((congrArg (A.placedSection n i) he'.symm).trans (hChart _ hw).1.symm)
  have hCoeff : ∀ᶠ n in atTop, ∀ z ∈ V, pbQD (q n) (g n) z z =
      pbQD (q n) (A.chart n i) (τn n z) (τn n z) * deriv (τn n) z ^ 2 := by
    filter_upwards [hglue, hτn', A.placed_chart i] with n h ⟨hDiff, hMap, _⟩ ⟨_, hChart, _⟩ z hz
    have he : g n =ᶠ[𝓝 z] A.chart n i ∘ τn n := by
      filter_upwards [hV.mem_nhds hz] with w hw using h hw
    rw [pbQD_diagonal_congr_of_eventuallyEq he]
    exact pbQD_diagonal_comp_complex (hq n) ((hDiff z hz).differentiableAt (hV.mem_nhds hz))
      (hChart _ (hKU (hMap hz))).2.2
  have hL : TendstoLocallyUniformlyOn
      (fun n z => pbQD (q n) (A.chart n i) z z) (Q (A.a i)) atTop U := by
    rwa [A.round i] at hLim
  have hQcont : ContinuousOn (Q (A.a i)) U := by
    apply (hQ.2 (A.a i)).continuousOn.mono
    intro z hz
    have hz' : z ∈ chartAt ℂ (A.a i) '' A.W i := (A.round i).symm ▸ hz
    obtain ⟨w, hw, rfl⟩ := hz'
    exact (chartAt ℂ (A.a i)).map_source (A.chartW i hw)
  have h := tendstoLocallyUniformlyOn_quadratic_change isOpen_ball hV
    (isCompact_closedBall _ _) hKU hL hQcont hτn.tendstoLocallyUniformlyOn
    (hτn'.mono fun _ h => h.1)
    (hMaps.mono subset_rfl (closedBall_subset_closedBall hrR.le))
    (hτn'.mono fun _ h => h.2.1) hCoeff
  apply h.congr_right
  intro z hz
  change Q (A.a i) (τ z) * deriv τ z ^ 2 = pbQD Q f z z
  rw [hτ]
  exact (pbQD_diagonal_in_chart hQ (hf z hz) (A.a i) (A.chartW i (hfW hz))).symm

end Thurston

