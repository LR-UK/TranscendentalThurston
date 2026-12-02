module

public import LiZhongQC.Ch07.S26_TeichmullerUniqueness
public import Thurston.Analysis.KQCCongr

@[expose] public section

/-! # Restriction of a holomorphic quadratic differential to an open subsurface (ANSWER Q0013)

For an open `O ⊆ S`, the charts of `O` restrict those of `S`. The restriction of a holomorphic
quadratic differential `q` to the chart targets of `O` is a holomorphic quadratic differential on
`O` (Li–Zhong `IsHolQuadDiff`). Used to puncture at an auxiliary regular point in the odd case of 3a.

* `restrictQD`, `restrictQD_eq`, `chart_subtype_apply`, `chart_subtype_symm_val`,
  `chart_subtype_target_subset`, `isHolQuadDiff_restrictQD`, `isKQCRS_restrict`.
* `restrictQD_eventuallyEq`, `isRegularPoint_restrictQD_iff`, `isNaturalParameterAt_restrictQD_iff`,
  `isZeroOfOrder_restrictQD_iff`, `isTeichmullerMap_restrict` (restriction of a Teichmüller map).
-/

open Set Filter Topology LiZhongQC
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace Thurston

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The restriction of `q` to the chart targets of an open subset. -/
def restrictQD (O : TopologicalSpace.Opens S) (q : S → ℂ → ℂ) (x : O) : ℂ → ℂ :=
  (chartAt ℂ x).target.indicator (q x)

theorem restrictQD_eq {O : TopologicalSpace.Opens S} {q : S → ℂ → ℂ} {x : O} {z : ℂ}
    (hz : z ∈ (chartAt ℂ x).target) : restrictQD O q x z = q x z :=
  indicator_of_mem hz _

theorem chart_subtype_apply {O : TopologicalSpace.Opens S} (x y : O) :
    chartAt ℂ x y = chartAt ℂ (x : S) (y : S) := rfl

theorem chart_subtype_symm_val {O : TopologicalSpace.Opens S} (x : O) {z : ℂ}
    (hz : z ∈ (chartAt ℂ x).target) :
    (((chartAt ℂ x).symm z : O) : S) = (chartAt ℂ (x : S)).symm z :=
  ((chartAt ℂ (x : S)).subtypeRestr_symm_eqOn (U := O) ⟨x⟩ hz).symm

theorem chart_subtype_source {O : TopologicalSpace.Opens S} (x y : O) :
    y ∈ (chartAt ℂ x).source ↔ (y : S) ∈ (chartAt ℂ (x : S)).source := by
  show y ∈ ((chartAt ℂ (x : S)).subtypeRestr ⟨x⟩).source ↔ _
  rw [OpenPartialHomeomorph.subtypeRestr_source]; rfl

theorem chart_subtype_target_subset {O : TopologicalSpace.Opens S} (x : O) :
    (chartAt ℂ x).target ⊆ (chartAt ℂ (x : S)).target := fun z hz => by
  have hs := (chartAt ℂ x).map_target hz
  have h1 := (chart_subtype_source x _).1 hs
  have h2 := (chartAt ℂ (x : S)).map_source h1
  have h3 : chartAt ℂ x ((chartAt ℂ x).symm z) = z := (chartAt ℂ x).right_inv hz
  rw [chart_subtype_apply] at h3
  rwa [h3] at h2

variable [IsManifold 𝓘(ℂ) ω S]

/-- **The restriction of a holomorphic quadratic differential to an open subsurface is
holomorphic.** -/
theorem isHolQuadDiff_restrictQD {q : S → ℂ → ℂ} (hq : IsHolQuadDiff q)
    (O : TopologicalSpace.Opens S) : IsHolQuadDiff (restrictQD O q) := by
  have hq' : IsDiffFamily 2 0 q ∧ ∀ x : S, DifferentiableOn ℂ (q x) (chartAt ℂ x).target := hq
  refine ⟨⟨fun x z hz => indicator_of_notMem hz _, fun x y z hz hzx => ?_⟩, fun x => ?_⟩
  · -- the transformation law
    have hzY : z ∈ (chartAt ℂ (y : S)).target := chart_subtype_target_subset y hz
    have hs : (((chartAt ℂ y).symm z : O) : S) = (chartAt ℂ (y : S)).symm z :=
      chart_subtype_symm_val y hz
    have hzx' : (chartAt ℂ (y : S)).symm z ∈ (chartAt ℂ (x : S)).source := by
      rw [← hs]; exact (chart_subtype_source x _).1 hzx
    have hτ : ∀ w ∈ (chartAt ℂ y).target,
        chartTransition x y w = chartTransition (x : S) (y : S) w := fun w hw => by
      show chartAt ℂ x ((chartAt ℂ y).symm w) = chartAt ℂ (x : S) ((chartAt ℂ (y : S)).symm w)
      rw [chart_subtype_apply, chart_subtype_symm_val y hw]
    have hτev : chartTransition x y =ᶠ[𝓝 z] chartTransition (x : S) (y : S) := by
      filter_upwards [(chartAt ℂ y).open_target.mem_nhds hz] with w hw
      exact hτ w hw
    have hτz : chartTransition x y z ∈ (chartAt ℂ x).target := (chartAt ℂ x).map_source hzx
    rw [restrictQD_eq hz, restrictQD_eq hτz, hτev.deriv_eq, hτ z hz]
    exact hq'.1.2 (x : S) (y : S) z hzY hzx'
  · -- holomorphy on the restricted chart targets
    intro z hz
    refine DifferentiableAt.differentiableWithinAt ?_
    have hd : DifferentiableAt ℂ (q x) z :=
      (hq'.2 (x : S)).differentiableAt ((chartAt ℂ (x : S)).open_target.mem_nhds
        (chart_subtype_target_subset x hz))
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [(chartAt ℂ x).open_target.mem_nhds hz] with w hw
    exact restrictQD_eq hw


omit [IsManifold 𝓘(ℂ) ω S] in
/-- **Restriction of a `K`-quasiconformal homeomorphism to open subsurfaces** (Q0013, the `qc` field):
if `f' : O₀ ≃ₜ O₁` agrees with `f` (`↑(f' x) = f x`), it is `K`-quasiconformal. -/
theorem isKQCRS_restrict {S₁ : Type*} [TopologicalSpace S₁] [ChartedSpace ℂ S₁] {f : S ≃ₜ S₁}
    {K : ℝ} (hf : IsKQCRS f K) {O₀ : TopologicalSpace.Opens S} {O₁ : TopologicalSpace.Opens S₁}
    {f' : O₀ ≃ₜ O₁} (hf' : ∀ x, (f' x : S₁) = f x) : IsKQCRS f' K := by
  refine ⟨hf.1, fun x => ?_⟩
  have hD'o : IsOpen (localMapDomain f' x) :=
    (chartAt ℂ x).isOpen_inter_preimage_symm
      ((chartAt ℂ (f' x)).open_source.preimage f'.continuous)
  have hsub : localMapDomain f' x ⊆ localMapDomain f (x : S) := by
    rintro z ⟨hz, hzs⟩
    refine ⟨chart_subtype_target_subset x hz, ?_⟩
    have h1 : ((f' ((chartAt ℂ x).symm z) : O₁) : S₁) ∈ (chartAt ℂ ((f' x : O₁) : S₁)).source :=
      (chart_subtype_source _ _).1 hzs
    rw [hf', hf', chart_subtype_symm_val x hz] at h1
    exact h1
  refine Thurston.IsKQC.congr (Thurston.IsKQC.restrict_open (hf.2 (x : S)) hD'o hsub) fun z hz => ?_
  show chartAt ℂ (f (x : S)) (f ((chartAt ℂ (x : S)).symm z)) =
    chartAt ℂ (f' x) (f' ((chartAt ℂ x).symm z))
  rw [chart_subtype_apply, hf', hf', chart_subtype_symm_val x hz.1]

omit [IsManifold 𝓘(ℂ) ω S] in
/-- The restricted differential agrees with `q` near the chart point. -/
theorem restrictQD_eventuallyEq {O : TopologicalSpace.Opens S} (q : S → ℂ → ℂ) (x : O) :
    restrictQD O q x =ᶠ[𝓝 (chartAt ℂ x x)] q (x : S) := by
  filter_upwards [(chartAt ℂ x).open_target.mem_nhds
    ((chartAt ℂ x).map_source (mem_chart_source ℂ x))] with w hw
  exact restrictQD_eq hw

omit [IsManifold 𝓘(ℂ) ω S] in
theorem isRegularPoint_restrictQD_iff {O : TopologicalSpace.Opens S} {q : S → ℂ → ℂ} (x : O) :
    IsRegularPoint (restrictQD O q) x ↔ IsRegularPoint q (x : S) := by
  unfold IsRegularPoint
  rw [restrictQD_eventuallyEq q x |>.self_of_nhds]; rfl

omit [IsManifold 𝓘(ℂ) ω S] in
theorem isNaturalParameterAt_restrictQD_iff {O : TopologicalSpace.Opens S} {q : S → ℂ → ℂ}
    (x : O) {ζ : ℂ → ℂ} :
    IsNaturalParameterAt (restrictQD O q) x ζ ↔ IsNaturalParameterAt q (x : S) ζ := by
  have hpt : chartAt ℂ x x = chartAt ℂ (x : S) (x : S) := rfl
  have hev := restrictQD_eventuallyEq q x
  unfold IsNaturalParameterAt
  rw [hpt] at hev ⊢
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, by filter_upwards [h4, hev] with z hz hz'; rw [hz, hz']⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, by filter_upwards [h4, hev] with z hz hz'; rw [hz, hz']⟩

omit [IsManifold 𝓘(ℂ) ω S] in
theorem isZeroOfOrder_restrictQD_iff {O : TopologicalSpace.Opens S} {q : S → ℂ → ℂ} (x : O)
    (m : ℕ) : IsZeroOfOrder (restrictQD O q) x m ↔ IsZeroOfOrder q (x : S) m := by
  unfold IsZeroOfOrder
  rw [meromorphicOrderAt_congr (nhdsWithin_le_nhds (restrictQD_eventuallyEq q x))]; rfl

/-- **Restriction of a Teichmüller map to open subsurfaces** (ANSWER Q0013): if `f' : O₀ ≃ₜ O₁` agrees
with a Teichmüller map `f` for `(q, q', k)`, then `f'` is a Teichmüller map for the restricted
differentials (given that the restriction of `q` is not identically zero). -/
theorem isTeichmullerMap_restrict {S₁ : Type*} [TopologicalSpace S₁] [ChartedSpace ℂ S₁]
    [IsManifold 𝓘(ℂ) ω S₁] {f : S ≃ₜ S₁} {q : S → ℂ → ℂ} {q' : S₁ → ℂ → ℂ} {k : ℝ}
    (hT : IsTeichmullerMap f q q' k) {O₀ : TopologicalSpace.Opens S}
    {O₁ : TopologicalSpace.Opens S₁} {f' : O₀ ≃ₜ O₁} (hf' : ∀ x, (f' x : S₁) = f x)
    (hne : restrictQD O₀ q ≠ 0) :
    IsTeichmullerMap f' (restrictQD O₀ q) (restrictQD O₁ q') k := by
  obtain ⟨K, hK⟩ := hT.qc
  refine ⟨⟨K, isKQCRS_restrict hK hf'⟩, isHolQuadDiff_restrictQD hT.initial O₀, hne,
    isHolQuadDiff_restrictQD hT.terminal O₁, hT.k_nonneg, hT.k_lt_one, fun p hp => ?_,
    fun p n hp => ?_⟩
  · obtain ⟨hreg', ζ, ζ', hζ, hζ', hev⟩ := hT.regular (p : S) ((isRegularPoint_restrictQD_iff p).1 hp)
    refine ⟨by rw [isRegularPoint_restrictQD_iff, hf']; exact hreg', ζ, ζ',
      (isNaturalParameterAt_restrictQD_iff p).2 hζ,
      by rw [isNaturalParameterAt_restrictQD_iff, hf']; exact hζ', ?_⟩
    have hpt : chartAt ℂ p p = chartAt ℂ (p : S) (p : S) := rfl
    have hpp : p ∈ (chartAt ℂ p).source := mem_chart_source ℂ p
    have hz₀ : chartAt ℂ p p ∈ localMapDomain f' p :=
      ⟨(chartAt ℂ p).map_source hpp, by
        show f' ((chartAt ℂ p).symm (chartAt ℂ p p)) ∈ (chartAt ℂ (f' p)).source
        rw [(chartAt ℂ p).left_inv hpp]; exact mem_chart_source ℂ (f' p)⟩
    have hDo : IsOpen (localMapDomain f' p) :=
      (chartAt ℂ p).isOpen_inter_preimage_symm
        ((chartAt ℂ (f' p)).open_source.preimage f'.continuous)
    rw [hpt] at hz₀ ⊢
    filter_upwards [hev, hDo.mem_nhds hz₀] with z hz hzD
    rw [← hz]
    congr 1
    show chartAt ℂ (f' p) (f' ((chartAt ℂ p).symm z)) =
      chartAt ℂ (f (p : S)) (f ((chartAt ℂ (p : S)).symm z))
    rw [chart_subtype_apply, hf', hf', chart_subtype_symm_val p hzD.1]
  · rw [isZeroOfOrder_restrictQD_iff, hf']
    exact hT.zero (p : S) n ((isZeroOfOrder_restrictQD_iff p n).1 hp)
end Thurston
