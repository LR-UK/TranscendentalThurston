module

public import Thurston.MS.ExtendById
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-! # Isotopies shrink at punctures (bridge step B2)

**Lemma** (`shrinksAtFrontier_of_punctured`). Let `Φ` be an ambient isotopy of an open subset
`U` of a Hausdorff space charted on `ℂ`. Suppose a frontier point `p` of `U` has a punctured
neighbourhood inside `U`. Then `Φ` shrinks at `p`: points close to `p` stay in any prescribed
neighbourhood of `p` at all times.

**Proof.** Take a small chart circle `C` around `p`, inside `U`. The set
`K = ⋃_t Φ_t⁻¹(C) ⊆ U` is compact, so it avoids a neighbourhood of `p`. For `x` near `p`, the path
`s ↦ Φ_s(x)` starts inside the chart disc bounded by `C` and never meets `C`. Since `[0, 1]` is
connected, it stays inside the disc.

This replaces the Harnack/comparison-surface argument when the frontier consists of isolated
points, e.g. `U = X ∖ A` with `A` finite. No hyperbolicity is needed; this matters for the
once-punctured torus, where no comparison surface exists.
-/

open Set Filter Topology TauCeti unitInterval Metric

namespace Thurston.MS

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] {U : Set Y}

/-- **Isotopies shrink at punctures.** -/
theorem shrinks_of_punctured (Φ : AmbientIsotopy U) {p : Y} (hp : p ∉ U)
    (hpunct : ∀ᶠ y in 𝓝[≠] p, y ∈ U) {N : Set Y} (hN : N ∈ 𝓝 p) :
    ∃ N' ∈ 𝓝 p, ∀ (t : I) (x : U), (x : Y) ∈ N' → (Φ.toContinuousMap (t, x) : Y) ∈ N := by
  set e := chartAt ℂ p with he
  have hpe : p ∈ e.source := mem_chart_source ℂ p
  set z₀ := e p with hz₀
  have hz₀t : z₀ ∈ e.target := e.map_source hpe
  -- a closed chart disc inside `N`, punctured inside `U`
  have hW : {y | y ∈ N ∧ (y ≠ p → y ∈ U)} ∈ 𝓝 p :=
    inter_mem hN (eventually_nhdsWithin_iff.1 hpunct)
  have hW' : e.symm ⁻¹' {y | y ∈ N ∧ (y ≠ p → y ∈ U)} ∩ e.target ∈ 𝓝 z₀ :=
    inter_mem ((e.continuousAt_symm hz₀t).preimage_mem_nhds (by rw [e.left_inv hpe]; exact hW))
      (e.open_target.mem_nhds hz₀t)
  obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.1 hW'
  set r := ε / 2 with hr
  have hr0 : 0 < r := by positivity
  have hcb : closedBall z₀ r ⊆ e.symm ⁻¹' {y | y ∈ N ∧ (y ≠ p → y ∈ U)} ∩ e.target :=
    (closedBall_subset_ball (by linarith)).trans hεW
  -- the circle lies in `U`
  have hcirc : ∀ z ∈ sphere z₀ r, e.symm z ∈ U := by
    intro z hz
    have hzc := hcb (sphere_subset_closedBall hz)
    refine hzc.1.2 fun h => ?_
    have h1 : z = z₀ := by rw [← e.right_inv hzc.2, h]
    rw [h1, mem_sphere, dist_self] at hz
    exact hr0.ne' hz.symm
  have hsymmc : ContinuousOn e.symm (closedBall z₀ r) :=
    e.continuousOn_symm.mono fun z hz => (hcb hz).2
  -- the compact set `K = ⋃_t Φ_t⁻¹(C)`
  set c : C(sphere z₀ r, U) := ⟨fun z => ⟨e.symm z, hcirc z z.2⟩,
    ((hsymmc.mono sphere_subset_closedBall).comp_continuous continuous_subtype_val
      fun z => z.2).subtype_mk _⟩ with hc
  haveI : CompactSpace (sphere z₀ r) := isCompact_iff_compactSpace.1 (isCompact_sphere z₀ r)
  set KU : Set U := range fun q : I × sphere z₀ r => Φ.symm.toContinuousMap (q.1, c q.2) with hKU
  have hKUc : IsCompact KU := isCompact_range (Φ.symm.toContinuousMap.continuous.comp
    (continuous_fst.prodMk (c.continuous.comp continuous_snd)))
  set KY : Set Y := Subtype.val '' KU with hKY
  have hKYc : IsClosed KY := (hKUc.image continuous_subtype_val).isClosed
  have hpK : p ∉ KY := by
    rintro ⟨x, -, hx⟩
    exact hp (hx ▸ x.2)
  -- the open disc and the closed disc in `Y`
  set B : Set Y := e.source ∩ e ⁻¹' ball z₀ r with hB
  have hBo : IsOpen B := e.isOpen_inter_preimage isOpen_ball
  have hpB : p ∈ B := ⟨hpe, mem_ball_self hr0⟩
  set Cl : Set Y := e.symm '' closedBall z₀ r with hCl
  have hClc : IsClosed Cl := ((isCompact_closedBall z₀ r).image_of_continuousOn hsymmc).isClosed
  have hBCl : B ⊆ Cl := fun y hy =>
    ⟨e y, ball_subset_closedBall hy.2, e.left_inv hy.1⟩
  have hBN : B ⊆ N := fun y hy => by
    have := (hcb (ball_subset_closedBall hy.2)).1.1
    rwa [e.left_inv hy.1] at this
  refine ⟨B ∩ KYᶜ, inter_mem (hBo.mem_nhds hpB) (hKYc.isOpen_compl.mem_nhds hpK),
    fun t x hx => ?_⟩
  -- the path `s ↦ Φ_s(x)` never meets the circle
  set γ : I → Y := fun s => (Φ.toContinuousMap (s, x) : Y) with hγ
  have hγc : Continuous γ :=
    continuous_subtype_val.comp (Φ.toContinuousMap.continuous.comp
      (continuous_id.prodMk continuous_const))
  have havoid : ∀ s, γ s ∈ B ∨ γ s ∈ Clᶜ := by
    intro s
    by_cases hs : γ s ∈ Cl
    · obtain ⟨z, hz, hzs⟩ := hs
      left
      have hzt : z ∈ e.target := (hcb hz).2
      by_cases hzb : z ∈ ball z₀ r
      · exact ⟨hzs ▸ e.map_target hzt, by rw [← hzs, mem_preimage, e.right_inv hzt]; exact hzb⟩
      · exfalso
        have hzsph : z ∈ sphere z₀ r := by
          rw [mem_sphere]; rw [mem_closedBall] at hz; rw [mem_ball, not_lt] at hzb; linarith
        apply hx.2
        refine ⟨Φ.symm.toContinuousMap (s, c ⟨z, hzsph⟩), ⟨(s, ⟨z, hzsph⟩), rfl⟩, ?_⟩
        have hcz : c ⟨z, hzsph⟩ = Φ.toContinuousMap (s, x) := Subtype.ext hzs
        rw [hcz, Φ.symm_apply_apply_slice]
    · exact Or.inr hs
  have hsub : (univ : Set I) ⊆ γ ⁻¹' B :=
    isPreconnected_univ.subset_left_of_subset_union (hBo.preimage hγc)
      (hClc.isOpen_compl.preimage hγc)
      (disjoint_left.2 fun s h1 h2 => h2 (hBCl h1))
      (fun s _ => havoid s) ⟨0, mem_univ _, by
        show (Φ.toContinuousMap (0, x) : Y) ∈ B
        rw [Φ.map_zero_left]; exact hx.1⟩
  exact hBN (hsub (mem_univ t))

/-- **Shrinking at frontiers made of punctures.** -/
theorem shrinksAtFrontier_of_punctured (hU : IsOpen U) (Φ : AmbientIsotopy U)
    (hpunct : ∀ p ∈ frontier U, ∀ᶠ y in 𝓝[≠] p, y ∈ U) :
    ShrinksAtFrontier U fun q => Φ.toContinuousMap q := fun p hp N hN =>
  shrinks_of_punctured Φ (fun h => (hU.frontier_eq ▸ hp).2 h) (hpunct p hp) hN

end Thurston.MS
