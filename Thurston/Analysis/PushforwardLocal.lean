module

public import Thurston.Analysis.PushforwardQD

@[expose] public section

/-! # The fibre formula agrees locally with the holomorphic inverse branches -/

open Set Filter Metric Topology Function LiZhongQC MeasureTheory
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

variable {Y X : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
  [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

/-- The derivatives of the forward chart map and an actual inverse branch
multiply to one at the matched point. -/
theorem deriv_pairExpr_mul_deriv_inverseBranch {G : Y → X}
    (a : X) {z : ℂ} (hz : z ∈ (chartAt ℂ a).target)
    {b : ℂ → Y} (hb : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) b z)
    (hG : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G (b z))
    (hproj : G ∘ b =ᶠ[𝓝 z] (chartAt ℂ a).symm)
    (y : Y) (hy : b z ∈ (chartAt ℂ y).source) :
    deriv (MS.pairExpr G y a) (chartAt ℂ y (b z)) *
      deriv (fun w => chartAt ℂ y (b w)) z = 1 := by
  let F := fun w => chartAt ℂ y (b w)
  let g := MS.pairExpr G y a
  have hF : DifferentiableAt ℂ F z := mdifferentiableAt_iff_differentiableAt.1
    ((mdifferentiableAt_atlas (chart_mem_atlas ℂ y) hy).comp z hb)
  have hzt : F z ∈ (chartAt ℂ y).target := (chartAt ℂ y).map_source hy
  have hza : G (b z) ∈ (chartAt ℂ a).source := by
    rw [show G (b z) = (chartAt ℂ a).symm z from hproj.self_of_nhds]
    exact (chartAt ℂ a).map_target hz
  have hFy : (chartAt ℂ y).symm (F z) = b z := (chartAt ℂ y).left_inv hy
  have hG' : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G ((chartAt ℂ y).symm (F z)) := by rwa [hFy]
  have hza' : (G ∘ (chartAt ℂ y).symm) (F z) ∈ (chartAt ℂ a).source := by
    change G ((chartAt ℂ y).symm (F z)) ∈ (chartAt ℂ a).source
    rwa [hFy]
  have hgz : DifferentiableAt ℂ g (F z) := mdifferentiableAt_iff_differentiableAt.1
    ((mdifferentiableAt_atlas (chart_mem_atlas ℂ a) hza').comp (F z)
      (hG'.comp (F z) (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ y) hzt)))
  have hev : g ∘ F =ᶠ[𝓝 z] id := by
    filter_upwards [hproj, (chartAt ℂ a).open_target.mem_nhds hz,
      hb.continuousAt.eventually ((chartAt ℂ y).open_source.mem_nhds hy)] with w h₁ h₂ h₃
    change chartAt ℂ a (G ((chartAt ℂ y).symm (chartAt ℂ y (b w)))) = w
    rw [(chartAt ℂ y).left_inv h₃, show G (b w) = (chartAt ℂ a).symm w from h₁,
      (chartAt ℂ a).right_inv h₂]
  have hmul : deriv g (F z) * deriv F z = 1 := by rw [← deriv_comp z hgz hF, hev.deriv_eq, deriv_id]
  exact hmul

/-- For an actual inverse branch, the pulled-back coefficient equals the
corresponding summand of the pushforward fibre formula. -/
theorem pbQD_diagonal_eq_pushforwardQDTerm (q : Y → ℂ → ℂ) {G : Y → X}
    (a : X) {z : ℂ} (hz : z ∈ (chartAt ℂ a).target)
    {b : ℂ → Y} (hb : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) b z)
    (hG : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G (b z))
    (hproj : G ∘ b =ᶠ[𝓝 z] (chartAt ℂ a).symm) :
    pbQD q b z z = pushforwardQDTerm q G a (b z) := by
  let y := b z
  let F := fun w => chartAt ℂ y (b w)
  let g := MS.pairExpr G y a
  have hFz : F z = chartAt ℂ y y := rfl
  have hmul : deriv g (F z) * deriv F z = 1 :=
    deriv_pairExpr_mul_deriv_inverseBranch a hz hb hG hproj y (mem_chart_source ℂ y)
  have hne : deriv g (F z) ≠ 0 := fun h => by simpa [h] using hmul
  have hinv : deriv F z = (deriv g (F z))⁻¹ := by
    apply (mul_left_cancel₀ hne)
    rw [hmul, mul_inv_cancel₀ hne]
  change q y (F z) * deriv F z ^ 2 = q y (chartAt ℂ y y) / deriv g (chartAt ℂ y y) ^ 2
  rw [hinv, inv_pow, div_eq_mul_inv, hFz]

variable [SecondCountableTopology Y]

/-- On a preferred target chart ball the pointwise fibre sum is the normal
sum of the actual holomorphic inverse branches. -/
theorem exists_pushforwardQD_eq_tsum_pbQD_on_ball {q : Y → ℂ → ℂ}
    {G : Y → X} {V : Set Y} (hV : IsOpen V) (hcov : IsCoveringMap (fun y : V => G y))
    (hG : ∀ y ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G y)
    (a : X) {z₀ : ℂ} {R : ℝ} (hR : 0 < R) (hD : ball z₀ R ⊆ (chartAt ℂ a).target) :
    let D := ball z₀ R
    let ι := (fun y : V => G y) ⁻¹' {(chartAt ℂ a).symm z₀}
    ∃ b : ι → ℂ → Y,
      (∀ i z, z ∈ D → b i z ∈ V ∧ MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (b i) z ∧
        G (b i z) = (chartAt ℂ a).symm z) ∧
      (∀ i, InjOn (b i) D) ∧ (Pairwise fun i j => Disjoint (b i '' D) (b j '' D)) ∧
      (⋃ i, b i '' D) = V ∩ G ⁻¹' ((chartAt ℂ a).symm '' D) ∧
      EqOn (pushforwardQD q G V a) (fun z => ∑' i, pbQD q (b i) z z) D := by
  intro D ι
  let U := (chartAt ℂ a).symm
  let z : D := ⟨z₀, mem_ball_self hR⟩
  letI : ContractibleSpace D := (convex_ball z₀ R).contractibleSpace ⟨z₀, mem_ball_self hR⟩
  letI : SimplyConnectedSpace D := SimplyConnectedSpace.ofContractible D
  have hU : ∀ w ∈ D, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) U w :=
    fun w hw => mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ a) (hD hw)
  have hUi : InjOn U D := (chartAt ℂ a).symm.injOn.mono hD
  obtain ⟨b, hb, hd, hUnion⟩ := exists_holomorphic_inverse_branches hV hcov hG
    (isOpen_ball (x := z₀) (ε := R)) hU hUi z
  refine ⟨b, fun i => (hb i).1, fun i => (hb i).2, hd, hUnion, ?_⟩
  intro w hw
  let C := (fun y : V => G y) ⁻¹' {U w}
  let F : ι → C := fun i => ⟨⟨b i w, ((hb i).1 w hw).1⟩, ((hb i).1 w hw).2.2⟩
  have hFi : Injective F := by
    intro i j h
    by_contra hne
    have he := congrArg (fun z : C => (z.1 : Y)) h
    exact Set.disjoint_left.1 (hd hne) (mem_image_of_mem _ hw) ⟨w, hw, he.symm⟩
  have hFs : Surjective F := by
    intro y
    have hy : (y.1 : Y) ∈ V ∩ G ⁻¹' (U '' D) := ⟨y.1.2, w, hw, y.2.symm⟩
    rw [← hUnion] at hy
    obtain ⟨i, v, hv, he⟩ := mem_iUnion.1 hy
    have hvw : v = w := hUi hv hw (((hb i).1 v hv).2.2.symm.trans ((congrArg G he).trans y.2))
    subst v
    exact ⟨i, Subtype.ext (Subtype.ext he)⟩
  let E : ι ≃ C := Equiv.ofBijective F ⟨hFi, hFs⟩
  rw [pushforwardQD, indicator_of_mem (hD hw), ← E.tsum_eq]
  refine tsum_congr fun i => ?_
  symm
  have hproj : G ∘ b i =ᶠ[𝓝 w] U := by
    filter_upwards [isOpen_ball.mem_nhds hw] with v hv
    exact ((hb i).1 v hv).2.2
  exact pbQD_diagonal_eq_pushforwardQDTerm q a (hD hw) ((hb i).1 w hw).2.1
    (hG _ ((hb i).1 w hw).1) hproj

end Thurston
