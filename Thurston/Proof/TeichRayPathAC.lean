module

public import Thurston.Proof.TeichmullerLocalLipschitz
public import Thurston.Levy.PiecewiseFlatLength

@[expose] public section

/-! # Locally Lipschitz coordinates of stretched piecewise smooth paths -/

open Set Filter Function Topology Metric LiZhongQC
open scoped Manifold ContDiff NNReal

namespace Thurston

variable {X Y : Type*} [TopologicalSpace X] [T1Space X] [ConnectedSpace X]
  [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- The preferred chart of a piecewise smooth path is locally Lipschitz,
including at the subdivision points and under constant endpoint extension. -/
theorem exists_lipschitzOnWith_path_extend_of_pieces
    {a b : X} (γ : Path a b) {n : ℕ} (τ : Fin (n + 1) → ℝ)
    (h₀ : τ 0 = 0) (h₁ : τ (Fin.last n) = 1) (hτ : Monotone τ)
    (e : Fin n → OpenPartialHomeomorph X ℂ)
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X)
    (p : Fin n → ℝ → ℂ)
    (h : ∀ i, let J := Icc (τ i.castSucc) (τ i.succ)
      ContDiffOn ℝ 1 (p i) J ∧ MapsTo (p i) J (e i).target ∧
        EqOn γ.extend ((e i).symm ∘ p i) J)
    (u : ℝ) :
    ∃ K : ℝ≥0, ∃ U ∈ 𝓝 u, LipschitzOnWith K (chartAt ℂ (γ.extend u) ∘ γ.extend) U := by
  let g (t : ℝ) : ℝ := (projIcc 0 1 zero_le_one t : Icc (0 : ℝ) 1)
  have hg : LipschitzWith 1 g := by
    intro x y
    exact (LipschitzWith.projIcc (a := 0) (b := 1) zero_le_one) x y
  have hProp (t : ℝ) : g t ∈ Icc (0 : ℝ) 1 := (projIcc 0 1 zero_le_one t).property
  have hgExt (t : ℝ) : γ.extend (g t) = γ.extend t := γ.extend_extends' _
  let x := γ.extend u
  let d := chartAt ℂ x
  have hU : γ.extend ⁻¹' d.source ∈ 𝓝 (g u) := by
    have hx : γ.extend (g u) = x := hgExt u
    apply γ.continuous_extend.continuousAt.preimage_mem_nhds
    rw [hx]
    exact d.open_source.mem_nhds (mem_chart_source ℂ x)
  obtain ⟨δ, hδ, hB⟩ := Metric.mem_nhds_iff.1 hU
  let l := max 0 (g u - δ / 2)
  let r := min 1 (g u + δ / 2)
  have hMap : MapsTo γ.extend (Icc l r) d.source := by
    intro w hw
    apply hB
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hL := (le_max_right 0 (g u - δ / 2)).trans hw.1
    have hR := hw.2.trans (min_le_right 1 (g u + δ / 2))
    constructor <;> linarith
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_of_piecewise_smooth_charts γ.extend τ hτ e he p h
    d (IsManifold.chart_mem_maximalAtlas x) (h₀.symm ▸ le_max_left _ _)
    (h₁.symm ▸ min_le_left _ _) hMap
  let U := g ⁻¹' ball (g u) (δ / 2)
  have hV : U ∈ 𝓝 u :=
    hg.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds _ (by positivity))
  have hMU : MapsTo g U (Icc l r) := by
    intro w hw
    change g w ∈ ball (g u) (δ / 2) at hw
    rw [mem_ball, Real.dist_eq, abs_lt] at hw
    exact ⟨max_le (hProp w).1 (by linarith [hw.1]), le_min (hProp w).2 (by linarith [hw.2])⟩
  refine ⟨K, U, hV, ?_⟩
  have hComp := hK.comp hg.lipschitzOnWith hMU
  rw [mul_one] at hComp
  intro s hs t ht
  have he := hComp hs ht
  change edist (d (γ.extend (g s))) (d (γ.extend (g t))) ≤ _ at he
  simpa only [hgExt, Function.comp_apply] using he

/-- The image path under a Teichmüller map is locally absolutely
continuous in its surface charts. -/
theorem locallyAC_of_comp_teichmuller
    {f : X ≃ₜ Y} {q : X → ℂ → ℂ} {r : Y → ℂ → ℂ} {k : ℝ}
    (h : IsTeichmullerMap f q r k) {Γ : ℝ → X} (hΓ : Continuous Γ)
    (hLoc : ∀ u, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 u, LipschitzOnWith K (chartAt ℂ (Γ u) ∘ Γ) U) :
    ∀ s : ℝ, ∃ (y : Y) (u v : ℝ), u < s ∧ s < v ∧
      MapsTo (f ∘ Γ) (Icc u v) (chartAt ℂ y).source ∧
      AbsolutelyContinuousOnInterval (chartAt ℂ y ∘ f ∘ Γ) u v := by
  intro s
  let x := Γ s
  let y := f x
  let a := chartAt ℂ x
  let b := chartAt ℂ y
  obtain ⟨K, U, hU, hK⟩ := hLoc s
  obtain ⟨L, V, hV, hL⟩ := exists_lipschitzOnWith_localMapExpr_of_teichmuller h x
  have hA : (a ∘ Γ) ⁻¹' V ∈ 𝓝 s := by
    exact ((a.continuousAt (mem_chart_source ℂ x)).comp hΓ.continuousAt).preimage_mem_nhds hV
  have hAs : Γ ⁻¹' a.source ∈ 𝓝 s :=
    hΓ.continuousAt.preimage_mem_nhds (a.open_source.mem_nhds (mem_chart_source ℂ x))
  have hBs : (f ∘ Γ) ⁻¹' b.source ∈ 𝓝 s :=
    (f.continuous.comp hΓ).continuousAt.preimage_mem_nhds
      (b.open_source.mem_nhds (mem_chart_source ℂ y))
  obtain ⟨δ, hδ, hBall⟩ := Metric.mem_nhds_iff.1
    (inter_mem (inter_mem (inter_mem hU hA) hAs) hBs)
  let u := s - δ / 2
  let v := s + δ / 2
  have hu : u < s := by dsimp [u]; linarith
  have hv : s < v := by dsimp [v]; linarith
  have hJ (w : ℝ) (hw : w ∈ Icc u v) : w ∈ ball s δ := by
    rw [mem_ball, Real.dist_eq, abs_lt]
    dsimp only [u, v] at hw
    constructor <;> linarith [hw.1, hw.2]
  have hJ' (w : ℝ) (hw : w ∈ Icc u v) := hBall (hJ w hw)
  refine ⟨y, u, v, hu, hv, fun _ hw => (hJ' _ hw).2, ?_⟩
  have hC : LipschitzOnWith (L * K) (localMapExpr f x ∘ a ∘ Γ) (Icc u v) :=
    hL.comp (hK.mono fun w hw => (hJ' w hw).1.1.1) (fun w hw => (hJ' w hw).1.1.2)
  have he : EqOn (localMapExpr f x ∘ a ∘ Γ) (b ∘ f ∘ Γ) (Icc u v) := by
    intro w hw
    change b (f (a.symm (a (Γ w)))) = b (f (Γ w))
    rw [a.left_inv (hJ' w hw).1.2]
  have hD : LipschitzOnWith (L * K) (b ∘ f ∘ Γ) (Icc u v) := by
    intro p hp q hq
    have hb := hC hp hq
    rwa [he hp, he hq] at hb
  apply LipschitzOnWith.absolutelyContinuousOnInterval
  simpa only [uIcc_of_le (hu.le.trans hv.le)] using hD

end Thurston