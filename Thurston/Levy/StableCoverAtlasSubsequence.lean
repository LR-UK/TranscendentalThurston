module

public import Thurston.Levy.StableCoverAtlas

@[expose] public section

/-! # Restricting the stable covering atlas to a common subsequence -/

open Set Filter Function Topology TauCeti TauCeti.UniversalCover
open scoped ContDiff Manifold
noncomputable section
namespace Thurston

/-- A further subsequence preserves the reference atlas and every
eventual section comparison, and restricts the moving charts. -/
def StableCoverAtlas.alongSubsequence
    {B : Type*} [TopologicalSpace B] [T2Space B] [LocallyPathConnectedSpace B]
    [SemilocallySimplyConnectedSpace B] [ChartedSpace ℂ B]
    {X Y : ℕ → Type*} [∀ n, TopologicalSpace (X n)] [∀ n, ChartedSpace ℂ (X n)]
    [∀ n, TopologicalSpace (Y n)] [∀ n, ChartedSpace ℂ (Y n)]
    [∀ n, IsManifold 𝓘(ℂ) ω (Y n)] {b : B} {H : Subgroup (FundamentalGroup B b)}
    {E : StableConformalPlacements (X := X) b} {p : (n : ℕ) → Y n → X n}
    (A : StableCoverAtlas E H p) (σ : ℕ → ℕ) (hσ : StrictMono σ) :
    StableCoverAtlas (E.alongSubsequence σ hσ) H (fun n => p (σ n)) where
  a := A.a
  P := A.P
  W := A.W
  U := A.U
  radius := A.radius
  radius_pos := A.radius_pos
  radius_small := A.radius_small
  openW := A.openW
  chartW := A.chartW
  partition := A.partition
  partition_sub := A.partition_sub
  round := A.round
  openU := A.openU
  reference := A.reference
  reference_projection := A.reference_projection
  reference_section := A.reference_section
  placedSection n := A.placedSection (σ n)
  placed_projection i := hσ.tendsto_atTop.eventually (A.placed_projection i)
  overlap i j x hi hj := hσ.tendsto_atTop.eventually (A.overlap i j x hi hj)
  chart n := A.chart (σ n)
  holomorphic n := A.holomorphic (σ n)
  placed_chart i := hσ.tendsto_atTop.eventually (A.placed_chart i)

/-- Locally uniform convergence is retained along any increasing subsequence. -/
theorem tendstoLocallyUniformlyOn_comp_strictMono
    {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {U : Set ℂ}
    (h : TendstoLocallyUniformlyOn F f atTop U) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    TendstoLocallyUniformlyOn (F ∘ σ) f atTop U := by
  intro s hs z hz
  obtain ⟨V, hV, hF⟩ := h s hs z hz
  exact ⟨V, hV, hσ.tendsto_atTop.eventually hF⟩

end Thurston

