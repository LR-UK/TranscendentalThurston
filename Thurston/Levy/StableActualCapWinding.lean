module

public import Thurston.Levy.StablePlacedCapConvergence
public import Thurston.Levy.PlacedCapWinding

@[expose] public section

/-! # Winding of a cap in the actual stable covering surfaces -/

open Set Filter Function Metric Topology LiZhongQC TauCeti TauCeti.UniversalCover
open scoped ContDiff Manifold
noncomputable section
namespace Thurston

/-- Winding only uses the tail on which the moving coefficients are continuous. -/
theorem eventually_cap_winding_of_eventually_continuousOn
    {U : Set ℂ} (hU : IsOpen U) {r : ℝ} (hr : 0 < r)
    {q : ℂ → ℂ} (F : ℕ → ℂ → ℂ)
    (hF : ∀ᶠ n in atTop, ContinuousOn (F n) U)
    (hconv : TendstoLocallyUniformlyOn F q atTop U)
    (hCircle : MapsTo (fun z : Circle => (r : ℂ) * (z : ℂ)) univ U)
    (α : C(Circle, {z : ℂ // z ≠ 0}))
    (hα : ∀ z : Circle, (α z : ℂ) = q ((r : ℂ) * (z : ℂ)) *
      (Complex.I * ((r : ℂ) * (z : ℂ))) ^ 2) :
    ∀ᶠ n in atTop, ∃ αn : C(Circle, {z : ℂ // z ≠ 0}),
      nonzeroLoopDegree αn = nonzeroLoopDegree α ∧
      ∀ z : Circle, (αn z : ℂ) = F n ((r : ℂ) * (z : ℂ)) *
        (Complex.I * ((r : ℂ) * (z : ℂ))) ^ 2 := by
  classical
  let F' (n : ℕ) : ℂ → ℂ := if ContinuousOn (F n) U then F n else fun _ => 0
  have hAgree : ∀ᶠ n in atTop, F' n = F n := hF.mono fun n hn => ite_eq_left hn
  have hCont (n : ℕ) : ContinuousOn (F' n) U := by
    by_cases h : ContinuousOn (F n) U
    · simp [F', h]
    · simpa [F', h] using (continuousOn_const (c := (0 : ℂ)) (s := U))
  have hconv' := hconv.congr_inseparable
    (hAgree.mono fun n hn z _ => Inseparable.of_eq (congrFun hn z).symm)
  have h := eventually_cap_winding_of_locallyUniform_coefficients hU hr F' hCont hconv' hCircle α hα
  filter_upwards [h, hAgree] with n hn he
  simpa only [he] using hn

/-- A finite atlas cover of a cap circle gives the limiting winding
for its actual placed parametrization. Patchwise agreement suffices. -/
theorem StableCoverAtlas.eventually_winding_on_placed_cap
    {B : Type*} [TopologicalSpace B] [T2Space B] [LocallyPathConnectedSpace B]
    [SemilocallySimplyConnectedSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ω B]
    {X Y : ℕ → Type*} [∀ n, TopologicalSpace (X n)] [∀ n, T2Space (X n)]
    [∀ n, ChartedSpace ℂ (X n)] [∀ n, IsManifold 𝓘(ℂ) ω (X n)]
    [∀ n, TopologicalSpace (Y n)] [∀ n, ChartedSpace ℂ (Y n)]
    [∀ n, IsManifold 𝓘(ℂ) ω (Y n)]
    {b : B} {H : Subgroup (FundamentalGroup B b)}
    {E : StableConformalPlacements (X := X) b} {p : (n : ℕ) → Y n → X n}
    (A : StableCoverAtlas E H p)
    (q : (n : ℕ) → Y n → ℂ → ℂ) (hq : ∀ n, IsHolQuadDiff (q n))
    (Q : SubgroupQuotient b H → ℂ → ℂ) (hQ : IsHolQuadDiff Q)
    (hLim : ∀ i, TendstoLocallyUniformlyOn
      (fun n z => pbQD (q n) (A.chart n i) z z) (Q (A.a i)) atTop (chartAt ℂ (A.a i) '' A.W i))
    {M : Type*} [Finite M] (i : M → ℕ) (V : M → Set ℂ) (hV : ∀ j, IsOpen (V j))
    (f : ℂ → SubgroupQuotient b H)
    (hf : ∀ j z, z ∈ V j → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f z)
    (hfW : ∀ j, MapsTo f (V j) (A.W (i j)))
    (g : (n : ℕ) → ℂ → Y n)
    (hg : ∀ j, ∀ᶠ n in atTop, ∀ z, z ∈ V j → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (g n) z)
    (r R : M → ℝ) (hr : ∀ j, 0 ≤ r j) (hrR : ∀ j, r j < R j) (hR : ∀ j, R j < A.radius (i j))
    (hsmall : ∀ j, MapsTo (chartAt ℂ (A.a (i j)) ∘ f) (V j)
      (closedBall (chartAt ℂ (A.a (i j)) (A.a (i j))) (r j)))
    (hHol : ∀ j, ∀ᶠ n in atTop, ∀ z ∈ V j, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (p n ∘ g n) z)
    (hAgree : ∀ j, ∀ᶠ n in atTop, ∀ z (hz : z ∈ V j),
      ∃ h : subgroupQuotientProj b H (f z) ∈ A.U (i j),
        g n z = A.placedSection n (i j) ⟨subgroupQuotientProj b H (f z), h⟩)
    {ρ : ℝ} (hρ : 0 < ρ) (hCircle : MapsTo (fun z : Circle => (ρ : ℂ) * (z : ℂ)) univ (⋃ j, V j))
    (α : C(Circle, {z : ℂ // z ≠ 0}))
    (hα : ∀ z : Circle, (α z : ℂ) = pbQD Q f ((ρ : ℂ) * (z : ℂ)) ((ρ : ℂ) * (z : ℂ)) *
      (Complex.I * ((ρ : ℂ) * (z : ℂ))) ^ 2) :
    TendstoLocallyUniformlyOn (fun n z => pbQD (q n) (g n) z z)
      (fun z => pbQD Q f z z) atTop (⋃ j, V j) ∧
    ∀ᶠ n in atTop, ∃ αn : C(Circle, {z : ℂ // z ≠ 0}),
      nonzeroLoopDegree αn = nonzeroLoopDegree α ∧
      ∀ z : Circle, (αn z : ℂ) = pbQD (q n) (g n) ((ρ : ℂ) * (z : ℂ)) ((ρ : ℂ) * (z : ℂ)) *
        (Complex.I * ((ρ : ℂ) * (z : ℂ))) ^ 2 := by
  let U := ⋃ j, V j
  have hU : IsOpen U := isOpen_iUnion hV
  have hconv : TendstoLocallyUniformlyOn (fun n z => pbQD (q n) (g n) z z)
      (fun z => pbQD Q f z z) atTop U := by
    apply tendstoLocallyUniformlyOn_iUnion hV
    intro j
    exact A.tendstoLocallyUniformlyOn_placed_cap_patch (i j) q hq Q hQ (hLim (i j))
      (hV j) f (hf j) (hfW j) g (hr j) (hrR j) (hR j) (hsmall j) (hHol j) (hAgree j)
  have hF : ∀ᶠ n in atTop, ContinuousOn (fun z => pbQD (q n) (g n) z z) U := by
    filter_upwards [Filter.eventually_all.2 hg] with n hn
    apply (differentiableOn_pbQD_diagonal (hq n) hU ?_).continuousOn
    intro z hz
    obtain ⟨j, hj⟩ := mem_iUnion.1 hz
    exact hn j z hj
  exact ⟨hconv, eventually_cap_winding_of_eventually_continuousOn hU hρ _ hF hconv hCircle α hα⟩

end Thurston

