module

public import Thurston.Levy.StableCoverAtlas
public import Thurston.Levy.StableMovingChartTransition

@[expose] public section

/-! # Coefficient compatibility on the actual placed atlas -/

open Set Filter Function Metric Topology LiZhongQC TauCeti TauCeti.UniversalCover
open scoped ContDiff Manifold
noncomputable section
namespace Thurston

variable {B : Type*} [TopologicalSpace B] [T2Space B] [LocallyPathConnectedSpace B]
  [SemilocallySimplyConnectedSpace B] [ChartedSpace ℂ B]
  {X Y : ℕ → Type*} [∀ n, TopologicalSpace (X n)] [∀ n, ChartedSpace ℂ (X n)]
  [∀ n, TopologicalSpace (Y n)] [∀ n, ChartedSpace ℂ (Y n)]
  [∀ n, IsManifold 𝓘(ℂ) ω (Y n)]
  {b : B} {H : Subgroup (FundamentalGroup B b)}
  {E : StableConformalPlacements (X := X) b} {p : (n : ℕ) → Y n → X n}

/-- The charts of the placed atlas have the exact eventual
coefficient law required for gluing their locally uniform limits. -/
theorem StableCoverAtlas.exists_coefficient_change (A : StableCoverAtlas E H p)
    (hp : ∀ n, IsCoveringMap (p n))
    (q : (n : ℕ) → Y n → ℂ → ℂ) (hq : ∀ n, IsHolQuadDiff (q n))
    (i j : ℕ) (x : SubgroupQuotient b H) (hxi : x ∈ A.W i) (hxj : x ∈ A.W j) :
    let z := chartAt ℂ (A.a j) x
    let τ := chartTransition (A.a i) (A.a j)
    ∃ (D : Set ℂ) (τn : ℕ → ℂ → ℂ),
      IsOpen D ∧ z ∈ D ∧ D ⊆ chartAt ℂ (A.a j) '' A.W j ∧
      TendstoLocallyUniformlyOn τn τ atTop D ∧
      (∀ᶠ n in atTop, DifferentiableOn ℂ (τn n) D) ∧
      ∀ᶠ n in atTop, pbQD (q n) (A.chart n j) z z =
        pbQD (q n) (A.chart n i) (τn n z) (τn n z) * deriv (τn n) z ^ 2 := by
  intro z τ
  let G := subgroupQuotientProj b H
  let u := G x
  let d (l : ℕ) := G (A.a l)
  let V (l : ℕ) := ball (chartAt ℂ (d l) (d l)) (A.radius l)
  have hV (l : ℕ) (hx : x ∈ A.W l) : chartAt ℂ (d l) u ∈ V l :=
    chartAt_limitingCover_apply (A.a l) x ▸ (A.round l).subset (mem_image_of_mem _ hx)
  have hVr (l : ℕ) : V l ⊆ ball (chartAt ℂ (d l) (d l)) (E.radius (d l)) :=
    ball_subset_ball (A.radius_small l).le
  have hSource (l : ℕ) (hx : x ∈ A.W l) : u ∈ (chartAt ℂ (d l)).source := by
    have h := (chartAt ℂ (A.a l)).map_source (A.chartW l hx)
    have hh := chartAt_limitingCover_symm_project (A.a l) h
    rw [(chartAt ℂ (A.a l)).left_inv (A.chartW l hx)] at hh
    rw [chartAt_limitingCover_apply] at hh
    have hTarget := E.radius_chart (d l) (ball_subset_closedBall (hVr l (hV l hx)))
    change u = (chartAt ℂ (d l)).symm (chartAt ℂ (d l) u) at hh
    exact hh.symm ▸ (chartAt ℂ (d l)).map_target hTarget
  have hz : z = chartAt ℂ (d j) u := chartAt_limitingCover_apply (A.a j) x
  obtain ⟨W, τn, hW, hzW, -, hconv, hτ⟩ := E.transition (d i) (d j) u
    (hSource i hxi) (hSource j hxj) (hVr i (hV i hxi)) (hVr j (hV j hxj))
  let D := W ∩ V j
  have hD : IsOpen D := hW.inter isOpen_ball
  have hzD : z ∈ D := ⟨hz.symm ▸ hzW, hz.symm ▸ hV j hxj⟩
  have hDj : D ⊆ chartAt ℂ (A.a j) '' A.W j := inter_subset_right.trans (A.round j).symm.subset
  have hconv' : TendstoLocallyUniformlyOn τn τ atTop D := by
    apply (hconv.mono inter_subset_left).congr_right
    intro w hw
    exact (chartTransition_limitingCover_eq_base (A.a i) (A.a j)
      ((image_mono (A.chartW j) |>.trans (chartAt ℂ (A.a j)).image_source_eq_target.subset)
        (hDj hw))).symm
  have hiτ : (chartAt ℂ (d i) ∘ (chartAt ℂ (d j)).symm) z ∈ V i := by
    rw [hz]
    change chartAt ℂ (d i) ((chartAt ℂ (d j)).symm (chartAt ℂ (d j) u)) ∈ V i
    rw [(chartAt ℂ (d j)).left_inv (hSource j hxj)]
    exact hV i hxi
  have hin : ∀ᶠ n in atTop, τn n z ∈ V i :=
    (hconv.tendsto_at hzD.1).eventually (isOpen_ball.mem_nhds hiτ)
  obtain ⟨hui, hri⟩ := A.reference_section i x hxi
  obtain ⟨huj, hrj⟩ := A.reference_section j x hxj
  obtain ⟨O, ⟨hOo, huO, hOp⟩, hO⟩ := (isOpen_isPathConnected_basis u).mem_iff.1
    ((A.openU j |>.inter (A.openU i)).mem_nhds ⟨huj, hui⟩)
  let : PathConnectedSpace O := isPathConnected_iff_pathConnectedSpace.mp hOp
  have hOU : O ⊆ A.U j := hO.trans inter_subset_left
  have hOV : O ⊆ A.U i := hO.trans inter_subset_right
  have hST : ∀ᶠ n in atTop, ∃ (hu : A.U j ⊆ E.core n) (hv : A.U i ⊆ E.core n),
      (∀ z : A.U j, p n (A.placedSection n j z) = E.place n ⟨z, hu z.2⟩) ∧
      (∀ z : A.U i, p n (A.placedSection n i z) = E.place n ⟨z, hv z.2⟩) ∧
      A.placedSection n j ⟨u, hOU huO⟩ = A.placedSection n i ⟨u, hOV huO⟩ := by
    filter_upwards [A.placed_projection j, A.placed_projection i, A.overlap j i u huj hui]
      with n ⟨hu, hpj⟩ ⟨hv, hpi⟩ hEq
    exact ⟨hu, hv, hpj, hpi, hEq.2 (hrj.trans hri.symm)⟩
  have hLocal : ∀ᶠ n in atTop, DifferentiableOn ℂ (τn n) D ∧
      τn n (chartAt ℂ (d j) u) ∈ V i ∧
      EqOn (E.chart n (d j)) (E.chart n (d i) ∘ τn n) D := by
    filter_upwards [hτ, hin] with n hh hn
    obtain ⟨hh, -, hEq⟩ := hh
    exact ⟨hh.mono inter_subset_left, hz ▸ hn, hEq.mono inter_subset_left⟩
  refine ⟨D, τn, hD, hzD, hDj, hconv', hLocal.mono (fun _ h => h.1), ?_⟩
  rw [hz]
  exact E.eventually_coefficient_change_of_placed_sheets p hp q hq (d j) (d i) u
    (A.radius_small j) (A.radius_small i) hOo hOU hOV huO (hSource j hxj)
    (fun n => A.placedSection n j) (fun n => A.placedSection n i) hST
    (fun n => A.chart n j) (fun n => A.chart n i)
    ((A.placed_chart j).mono (fun _ ⟨h, he, _⟩ => ⟨h, he⟩))
    ((A.placed_chart i).mono (fun _ ⟨h, he, _⟩ => ⟨h, he⟩))
    τn hD (hz ▸ hzD) (hV j hxj) hLocal

end Thurston
