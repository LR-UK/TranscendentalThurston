module

public import LiZhongQC.Lemmas.S32wSymmExtEnds
public import LiZhongQC.Lemmas.S32wSymmetricExtension
public import LiZhongQC.Lemmas.LV81PunctureRemovable

@[expose] public section

/-! # Quasiconformal maps of punctured surfaces extend over the punctures

**Theorem** (`isKQCRS_extend`). Let `F₀`, `F₁` be finite-type structures of type `(g, n, 0)` on
`S₀`, `S`, let `f : S₀ → S` be `K`-quasiconformal, and let `fb` be a homeomorphism of the
compactifications with `fb ∘ ι₀ = ι₁ ∘ f`. Li–Zhong's `s82lc_extend_homeomorph` supplies such an
`fb`. Then `fb` is `K`-quasiconformal.

**Proof.** Li–Zhong's local-to-global criterion (`s32w_se_isKQCRS_of_local`) reduces this to a
neighbourhood of each chart centre `z₀`.
- On a small punctured disc around `z₀`, the local expression of `fb` is the coordinate expression
  of `f` (`s32w_se_coord_isKQC`), so it is `K`-QC. The only puncture this disc could meet is the
  centre.
- Its image is bounded, by continuity of `fb` at the centre.
- A `K`-QC map is removable at an isolated point (`lv81_puncture_removable`). The filled value is
  the value of `fb`, by continuity.
-/

universe u

open Set Filter Topology LiZhongQC
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

variable {S₀ : Type u} [TopologicalSpace S₀] [ChartedSpace ℂ S₀] [T2Space S₀]
  [ConnectedSpace S₀] [IsManifold 𝓘(ℂ) ω S₀]
  {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] [T2Space S] [ConnectedSpace S]
  [IsManifold 𝓘(ℂ) ω S]

/-- **Extension over the punctures preserves `K`-quasiconformality.** -/
theorem isKQCRS_extend {g n g' n' : ℕ} (F₀ : FiniteTypeStructure S₀ g n 0)
    (F₁ : FiniteTypeStructure S g' n' 0) {f : S₀ ≃ₜ S} {K : ℝ} (hf : IsKQCRS f K)
    {fb : F₀.X.carrier ≃ₜ F₁.X.carrier} (hfb : ∀ s, fb (F₀.ι s) = F₁.ι (f s)) :
    IsKQCRS fb K := by
  classical
  refine s32w_se_isKQCRS_of_local fb hf.1 fun y => ?_
  set φ := chartAt ℂ y with hφ
  set β := chartAt ℂ (fb y) with hβ
  have hyφ : y ∈ φ.source := mem_chart_source ℂ y
  set z₀ := φ y with hz₀
  have hz₀t : z₀ ∈ φ.target := φ.map_source hyφ
  set h : ℂ → ℂ := localMapExpr fb y with hh
  have hhdef : ∀ z, h z = β (fb (φ.symm z)) := fun z => rfl
  have hhz₀ : h z₀ = β (fb y) := by rw [hhdef, φ.left_inv hyφ]
  -- continuity of the local expression at the centre
  have hφs : ContinuousAt φ.symm z₀ := φ.continuousAt_symm hz₀t
  have hfbφ : ContinuousAt (fun z => fb (φ.symm z)) z₀ :=
    fb.continuous.continuousAt.comp hφs
  have hfbz₀ : fb (φ.symm z₀) = fb y := by rw [φ.left_inv hyφ]
  have hcont : ContinuousAt h z₀ := by
    have hβc : ContinuousAt β (fb (φ.symm z₀)) := by
      rw [hfbz₀]; exact β.continuousAt (mem_chart_source ℂ (fb y))
    exact ContinuousAt.comp (g := β) (f := fun z => fb (φ.symm z)) hβc hfbφ
  -- a neighbourhood on which everything is defined
  have hPfin : ((↑F₀.P : Set F₀.X.carrier) \ {y}).Finite := F₀.P.finite_toSet.diff
  have hN : ∀ᶠ z in 𝓝 z₀, z ∈ φ.target ∧ fb (φ.symm z) ∈ β.source ∧
      φ.symm z ∉ (↑F₀.P : Set F₀.X.carrier) \ {y} ∧ h z ∈ Metric.ball (h z₀) 1 := by
    refine Filter.Eventually.and (show ∀ᶠ z in 𝓝 z₀, z ∈ φ.target from
      φ.open_target.mem_nhds hz₀t) (Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_))
    · have hβs : β.source ∈ 𝓝 (fb (φ.symm z₀)) := by
        rw [hfbz₀]; exact β.open_source.mem_nhds (mem_chart_source ℂ (fb y))
      exact hfbφ.preimage_mem_nhds hβs
    · have hy : y ∉ (↑F₀.P : Set F₀.X.carrier) \ {y} := fun h' => h'.2 rfl
      have hPs : ((↑F₀.P : Set F₀.X.carrier) \ {y})ᶜ ∈ 𝓝 (φ.symm z₀) := by
        rw [φ.left_inv hyφ]; exact hPfin.isClosed.isOpen_compl.mem_nhds hy
      exact hφs.preimage_mem_nhds hPs
    · exact hcont.preimage_mem_nhds (Metric.ball_mem_nhds _ one_pos)
  obtain ⟨ρ, hρ, hρN⟩ := Metric.mem_nhds_iff.1 hN
  set G : Set ℂ := Metric.ball z₀ ρ \ {z₀} with hG
  have hGo : IsOpen G := Metric.isOpen_ball.sdiff isClosed_singleton
  have hGt : G ⊆ φ.target := fun z hz => (hρN hz.1).1
  -- points of the punctured disc lie in the range of `ι₀`
  have hrange : ∀ z ∈ G, φ.symm z ∈ range F₀.ι := by
    intro z hz
    rw [F₀.range_ι]
    have hD : (⋃ j : Fin 0, F₀.D j) = ∅ := by simp
    rw [hD, union_empty]
    intro hzP
    have hne : φ.symm z ≠ y := fun h' => by
      have := φ.right_inv (hGt hz)
      rw [h'] at this
      exact hz.2 (mem_singleton_iff.2 this.symm)
    exact (hρN hz.1).2.2.1 ⟨hzP, hne⟩
  set s : ℂ → S₀ := fun z => Function.invFun F₀.ι (φ.symm z) with hsdef
  have hs : ∀ z ∈ G, F₀.ι (s z) = φ.symm z := fun z hz => Function.invFun_eq (hrange z hz)
  have hmaps : ∀ z ∈ G, F₁.ι (f (s z)) ∈ β.source := fun z hz => by
    rw [← hfb, hs z hz]; exact (hρN hz.1).2.1
  have hα : ∀ a : S₀, F₀.ι a ∈ φ.source →
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ (F₀.ι a) ∧ MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ.symm (φ (F₀.ι a)) :=
    fun a ha => ⟨mdifferentiableAt_atlas (chart_mem_atlas ℂ y) ha,
      mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ y) (φ.map_source ha)⟩
  have hβd : ∀ a : S, F₁.ι a ∈ β.source →
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) β (F₁.ι a) ∧ MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) β.symm (β (F₁.ι a)) :=
    fun a ha => ⟨mdifferentiableAt_atlas (chart_mem_atlas ℂ (fb y)) ha,
      mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ (fb y)) (β.map_source ha)⟩
  have hK0 : IsKQC (fun z => β (F₁.ι (f (s z)))) G K :=
    s32w_se_coord_isKQC F₀.embedding F₀.holomorphic F₁.embedding F₁.holomorphic hf φ β hα hβd
      hGo hGt hs hmaps
  have hK : IsKQC h G K := ad_isKQC_congr hK0 fun z hz => by
    show β (fb (φ.symm z)) = β (F₁.ι (f (s z)))
    rw [← hfb, hs z hz]
  have hbdd : Bornology.IsBounded (h '' G) := by
    refine (Metric.isBounded_ball (x := h z₀) (r := 1)).subset ?_
    rintro _ ⟨z, hz, rfl⟩
    exact (hρN hz.1).2.2.2
  have hz₀G : z₀ ∉ G := fun h' => h'.2 rfl
  obtain ⟨w₀, hlim, -, hupd⟩ := lv81_puncture_removable hK hρ subset_rfl hz₀G hbdd
  have hw₀ : w₀ = h z₀ :=
    tendsto_nhds_unique hlim (hcont.tendsto.mono_left nhdsWithin_le_nhds)
  rw [hw₀, Function.update_eq_self] at hupd
  have hins : insert z₀ G = Metric.ball z₀ ρ := by
    rw [hG, insert_diff_singleton, insert_eq_of_mem (Metric.mem_ball_self hρ)]
  rw [hins] at hupd
  exact ⟨Metric.ball z₀ ρ, Metric.isOpen_ball, Metric.mem_ball_self hρ, hupd⟩

end Thurston

end
