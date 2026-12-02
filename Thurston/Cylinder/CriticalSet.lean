module

public import Thurston.Cylinder.Trajectory
public import LiZhongQC.Lemmas.BranchedLiftBook
public import LiZhongQC.Lemmas.SchottkyBranchedFinal

@[expose] public section

/-! # The vertical critical set on the punctured surface (Stage 5.2, steps 3a/3b)

* `mdifferentiableAt_invFun_of_isOpenEmbedding`: the inverse of a holomorphic open embedding of
  Riemann surfaces is holomorphic on its range.
* `differentiableAt_trajChartExpr`: a holomorphic map has a differentiable local expression at the
  chart point.

These supply the hypotheses `hg`, `hP` of `isAreaNull_s26v_E_of_cover` for `g = ι⁻¹ ∘ pr`, with
`ι` the inclusion of a finite-type surface into its closed surface (Li–Zhong `FiniteTypeStructure`).
-/

open Set Filter Topology MeasureTheory LiZhongQC TauCeti Function
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

variable {Y Z : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y]
  [TopologicalSpace Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) 1 Z]

/-- A holomorphic map has a differentiable local expression (`trajChartExpr`) at the chart
point. -/
theorem differentiableAt_trajChartExpr {g : Y → Z} {y : Y}
    (hg : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g y) :
    DifferentiableAt ℂ (trajChartExpr g y) (chartAt ℂ y y) := by
  have hy : y ∈ (chartAt ℂ y).source := mem_chart_source ℂ y
  refine differentiableAt_chartExpr (IsManifold.chart_mem_maximalAtlas y)
    (IsManifold.chart_mem_maximalAtlas (g y)) ⟨(chartAt ℂ y).map_source hy, ?_⟩ ?_
  · show g ((chartAt ℂ y).symm (chartAt ℂ y y)) ∈ (chartAt ℂ (g y)).source
    rw [(chartAt ℂ y).left_inv hy]
    exact mem_chart_source ℂ (g y)
  · rw [(chartAt ℂ y).left_inv hy]
    exact hg

/-- **The inverse of a holomorphic open embedding is holomorphic on its range.** -/
theorem mdifferentiableAt_invFun_of_isOpenEmbedding [Nonempty Y] {ι : Y → Z}
    (hι : IsOpenEmbedding ι) (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) ι) (s : Y) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (invFun ι) (ι s) := by
  have hinj := hι.injective
  have hs : invFun ι (ι s) = s := leftInverse_invFun hinj s
  set e := hι.toOpenPartialHomeomorph ι with he
  have hev : invFun ι =ᶠ[𝓝 (ι s)] e.symm := by
    filter_upwards [hι.isOpen_range.mem_nhds (mem_range_self s)] with z hz
    obtain ⟨t, rfl⟩ := hz
    rw [leftInverse_invFun hinj t, hι.toOpenPartialHomeomorph_left_inv]
  have hcont : ContinuousAt (invFun ι) (ι s) := by
    refine (e.continuousAt_symm ?_).congr hev.symm
    rw [hι.toOpenPartialHomeomorph_target]
    exact mem_range_self s
  refine mdifferentiableAt_of_differentiableAt_localExpr hcont ?_
  set σ := chartAt ℂ s with hσ
  set κ := chartAt ℂ (ι s) with hκ
  have hσm : σ ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 Y := IsManifold.chart_mem_maximalAtlas s
  have hκm : κ ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 Z := IsManifold.chart_mem_maximalAtlas (ι s)
  set H := chartExpr σ κ ι with hH
  set U := chartDomain σ κ ι with hU
  have hUo : IsOpen U := isOpen_chartDomain hι.continuous σ κ
  have hHd : DifferentiableOn ℂ H U := fun w hw =>
    (differentiableAt_chartExpr hσm hκm hw (hh _)).differentiableWithinAt
  have hHi : InjOn H U := by
    intro a ha b hb hab
    have h1 : ι (σ.symm a) = ι (σ.symm b) := κ.injOn ha.2 hb.2 hab
    exact σ.symm.injOn ha.1 hb.1 (hinj h1)
  have hHU : IsOpen (H '' U) := isOpen_image_of_differentiableOn_of_injOn hUo hHd hHi
  have hsσ : s ∈ σ.source := mem_chart_source ℂ s
  have hσU : σ s ∈ U := by
    refine ⟨σ.map_source hsσ, ?_⟩
    show ι (σ.symm (σ s)) ∈ κ.source
    rw [σ.left_inv hsσ]; exact mem_chart_source ℂ (ι s)
  have hHs : H (σ s) = κ (ι s) := by
    show κ (ι (σ.symm (σ s))) = κ (ι s)
    rw [σ.left_inv hsσ]
  have hmem : κ (ι s) ∈ H '' U := ⟨σ s, hσU, hHs⟩
  have hloc : localExpr (invFun ι) (ι s) =ᶠ[𝓝 (κ (ι s))] invFunOn H U := by
    filter_upwards [hHU.mem_nhds hmem] with z hz
    obtain ⟨w, hw, rfl⟩ := hz
    rw [hHi.leftInvOn_invFunOn hw]
    have hιw : ι (σ.symm w) ∈ κ.source := hw.2
    show chartAt ℂ (invFun ι (ι s)) (invFun ι (κ.symm (κ (ι (σ.symm w))))) = w
    rw [hs, κ.left_inv hιw, leftInverse_invFun hinj, σ.right_inv hw.1]
  have hd : DifferentiableAt ℂ (invFunOn H U) (κ (ι s)) :=
    (hHd.invFunOn hUo hHi).differentiableAt (hHU.mem_nhds hmem)
  exact hd.congr_of_eventuallyEq hloc

section Instance

universe u

variable {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace ℂ S₀] [TopologicalSpace S]
  [ChartedSpace ℂ S] [T2Space S₀] [ConnectedSpace S₀] [IsManifold 𝓘(ℂ) ω S₀]
  [T2Space S] [ConnectedSpace S] [IsManifold 𝓘(ℂ) ω S]

/-- **The vertical critical set of the initial differential of an admissible Teichmüller map is
area-null** (an even number `2n` of punctures, no boundary). The vertical trajectories of `q` are
the horizontal trajectories of `-q`.

The proof lifts to Li–Zhong's branched double cover (`s82bc_exists_branched_double_cover`,
`s82lc_lift_teichmullerMap_double_cover_ext`). There the lifted differential is holomorphic and
nonzero and pulls back from `q`. Then it applies `isAreaNull_s26v_E_of_cover`. -/
theorem isAreaNull_s26v_E_neg_of_admissible {g n : ℕ} (hgn : g ≠ 0 ∨ n ≠ 0)
    (F₀ : FiniteTypeStructure S₀ g (2 * n) 0) (F₁ : FiniteTypeStructure S g (2 * n) 0)
    {f₀ : S₀ ≃ₜ S} {q : S₀ → ℂ → ℂ} {q' : S → ℂ → ℂ} {k : ℝ}
    (hf₀ : IsAdmissibleTeichmullerMap F₀ f₀ q q' k) : IsAreaNull (s26v_E (-q)) := by
  classical
  have : Nonempty S₀ := ConnectedSpace.toNonempty
  obtain ⟨X', pr, -, hdiff, hsurj, hfib, hfibP, -⟩ := s82bc_exists_branched_double_cover
    (X := F₀.X.carrier) (g := g) (n := n) hgn F₀.genus F₀.P F₀.card_P
  obtain ⟨X₁', pr₁, -, -, -, -, f₀', f', qtil, qtil', -, -, hT, -, -, -, hpb, -⟩ :=
    s82lc_lift_teichmullerMap_double_cover_ext F₀ F₁ ⟨hdiff, hsurj, hfib, hfibP⟩ hf₀ hf₀.2.qc
      (ContinuousMap.Homotopic.refl _)
  have : SecondCountableTopology X'.carrier := ChartedSpace.secondCountable_of_sigmaCompact ℂ _
  have hrange : (range F₀.ι)ᶜ ⊆ (F₀.P : Set F₀.X.carrier) := by
    rw [F₀.range_ι]; simp
  have hfin : (pr ⁻¹' (range F₀.ι)ᶜ).Finite := by
    refine Set.Finite.subset ?_ (preimage_mono hrange)
    rw [← Set.biUnion_preimage_singleton]
    exact F₀.P.finite_toSet.biUnion fun x hx =>
      Set.finite_of_ncard_ne_zero (by rw [hfibP x hx]; exact one_ne_zero)
  have hg : ∀ y, pr y ∈ range F₀.ι → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (invFun F₀.ι ∘ pr) y := by
    rintro y ⟨s, hs⟩
    have h := mdifferentiableAt_invFun_of_isOpenEmbedding F₀.embedding F₀.holomorphic s
    rw [hs] at h
    exact h.comp y (hdiff y)
  refine isAreaNull_s26v_E_of_cover (X' := X'.carrier) (qh := -qtil) (q := -q) (pr := pr)
    (ι := F₀.ι) ?_ (neg_ne_zero.2 hT.initial_ne) F₀.embedding.injective (fun s => hsurj _) hfin
    hg (fun y hy => differentiableAt_trajChartExpr (hg y hy)) ?_
  · show -qtil ∈ holQuadDiffSubmodule _
    exact neg_mem hT.initial
  · rintro y ⟨s, hs⟩
    have hgy : (invFun F₀.ι ∘ pr) y = s := by
      show invFun F₀.ι (pr y) = s
      rw [← hs]; exact leftInverse_invFun F₀.embedding.injective s
    have htce : trajChartExpr (invFun F₀.ι ∘ pr) y =
        fun w => chartAt ℂ s (invFun F₀.ι (pr ((chartAt ℂ y).symm w))) := by
      funext w
      simp only [trajChartExpr, comp_apply]
      rw [show invFun F₀.ι (pr y) = s from hgy]
    rw [htce, hgy]
    filter_upwards [hpb y s hs.symm] with z hz
    simp only [Pi.neg_apply]
    rw [hz]
    ring

end Instance

end Thurston
