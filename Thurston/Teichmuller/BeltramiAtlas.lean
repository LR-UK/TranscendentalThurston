module

public import Thurston.Analysis.BeltramiTransition
public import Thurston.MS.DiscSolution
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Thurston.Teichmuller.QCCalculus

@[expose] public section

/-! # The surface Beltrami problem by local solutions (stage 2, `σX` existence)

**Data** (`BeltramiData S`): a measurable conformal structure on a Riemann surface `S`, given in the
preferred charts. For each `x`, `μ x : ℂ → ℂ` is bounded by `k < 1` almost everywhere, and on
chart overlaps it obeys the transformation law of a Beltrami differential:
`μ x z = μ y (T z) · conj (T' z) / T' z` almost everywhere, with
`T = chartAt y ∘ (chartAt x)⁻¹`.

**Construction.** Write `c_x = chartAt x x`. Solve the Beltrami equation on the unit disc for
`ν_x(u) = μ x (u + c_x)` (`exists_discNormalizedSolution`), giving `w_x`. The new chart at `x` is
`w_x ∘ (· - c_x) ∘ chartAt x`, on the chart preimage of `c_x + Δ`.

The type synonym `BeltramiSurface d` carries these charts (`instChartedSpace`). Its transitions are
holomorphic (`differentiableOn_comp_conformal_comp_invFunOn`), so it is a complex manifold.
-/

universe u

open MeasureTheory Filter Set Function Complex LiZhongQC
open scoped Topology ComplexConjugate Manifold ContDiff

noncomputable section

namespace Thurston

/-- A measurable conformal structure on `S`, in the preferred charts. -/
structure BeltramiData (S : Type u) [TopologicalSpace S] [ChartedSpace ℂ S] where
  /-- The Beltrami coefficient in the chart at `x`. -/
  μ : S → ℂ → ℂ
  /-- The uniform bound. -/
  k : ℝ
  k_nonneg : 0 ≤ k
  k_lt_one : k < 1
  meas : ∀ x, AEStronglyMeasurable (μ x) volume
  bound : ∀ x, ∀ᵐ z ∂volume, ‖μ x z‖ ≤ k
  compat : ∀ x y, ∀ᵐ z ∂volume, z ∈ ((chartAt ℂ x).symm ≫ₕ chartAt ℂ y).source →
    μ x z = μ y ((chartAt ℂ y ∘ (chartAt ℂ x).symm) z) *
      (conj (deriv (chartAt ℂ y ∘ (chartAt ℂ x).symm) z) /
        deriv (chartAt ℂ y ∘ (chartAt ℂ x).symm) z)

namespace BeltramiData

variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] (d : BeltramiData S)

/-- The chart centre `c_x = chartAt x x`. -/
def centre (x : S) : ℂ := chartAt ℂ x x

/-- The translated coefficient `ν_x(u) = μ x (u + c_x)`. -/
def discCoeff (x : S) (u : ℂ) : ℂ := d.μ x (u + centre x)

theorem isBeltramiCoeff_discCoeff (x : S) : IsBeltramiCoeff (d.discCoeff x) unitDisc d.k := by
  have hmp : MeasurePreserving (fun u : ℂ => u + centre x) volume volume :=
    measurePreserving_add_right volume (centre x)
  refine ⟨((d.meas x).comp_measurePreserving hmp).restrict, ?_⟩
  exact ae_restrict_of_ae (hmp.quasiMeasurePreserving.ae (d.bound x))

theorem exists_solution (x : S) :
    ∃ w, IsDiscNormalizedSolution w (d.discCoeff x) ∧
      IsKQC w unitDisc ((1 + d.k) / (1 - d.k)) :=
  MS.exists_discNormalizedSolution d.k_nonneg d.k_lt_one (d.isBeltramiCoeff_discCoeff x)

/-- The chosen local solution `w_x`. -/
noncomputable def sol (x : S) : ℂ → ℂ := Classical.choose (d.exists_solution x)

theorem sol_spec (x : S) : IsDiscNormalizedSolution (d.sol x) (d.discCoeff x) ∧
    IsKQC (d.sol x) unitDisc ((1 + d.k) / (1 - d.k)) :=
  Classical.choose_spec (d.exists_solution x)

/-- The dilatation constant of the local solutions. -/
noncomputable def K : ℝ := (1 + d.k) / (1 - d.k)

theorem isKQC_sol (x : S) : IsKQC (d.sol x) unitDisc d.K := (d.sol_spec x).2

theorem image_sol (x : S) : d.sol x '' unitDisc = unitDisc := (d.sol_spec x).1.2.1

theorem ae_complexDilatation_sol (x : S) :
    ∀ᵐ u ∂volume, u ∈ unitDisc → complexDilatation (d.sol x) u = d.discCoeff x u :=
  ae_imp_of_ae_restrict (d.sol_spec x).1.2.2.1

theorem isHomeomorphOnto_sol (x : S) : IsHomeomorphOnto (d.sol x) unitDisc unitDisc := by
  have h := (d.isKQC_sol x).2.2.1
  rwa [d.image_sol x] at h

/-- The local solution as a partial homeomorphism of the unit disc. -/
noncomputable def discChart (x : S) : OpenPartialHomeomorph ℂ ℂ where
  toFun := d.sol x
  invFun := invFunOn (d.sol x) unitDisc
  source := unitDisc
  target := unitDisc
  map_source' z hz := by
    rw [← d.image_sol x]
    exact mem_image_of_mem _ hz
  map_target' u hu := invFunOn_mem (show u ∈ d.sol x '' unitDisc by rw [d.image_sol x]; exact hu)
  left_inv' z hz := (d.isHomeomorphOnto_sol x).2.1.leftInvOn_invFunOn hz
  right_inv' u hu := invFunOn_eq (show u ∈ d.sol x '' unitDisc by rw [d.image_sol x]; exact hu)
  open_source := Metric.isOpen_ball
  open_target := Metric.isOpen_ball
  continuousOn_toFun := (d.isHomeomorphOnto_sol x).1
  continuousOn_invFun := (d.isHomeomorphOnto_sol x).2.2.2

@[simp] theorem coe_discChart (x : S) : ⇑(d.discChart x) = d.sol x := rfl

@[simp] theorem discChart_source (x : S) : (d.discChart x).source = unitDisc := rfl

@[simp] theorem discChart_target (x : S) : (d.discChart x).target = unitDisc := rfl

@[simp] theorem coe_discChart_symm (x : S) :
    ⇑(d.discChart x).symm = invFunOn (d.sol x) unitDisc := rfl

/-- The translation `u ↦ u - c_x`. -/
noncomputable def shift (x : S) : OpenPartialHomeomorph ℂ ℂ :=
  (Homeomorph.addRight (-centre x)).toOpenPartialHomeomorph

/-- The new chart at `x`: `w_x ∘ (· - c_x) ∘ chartAt x`. -/
noncomputable def newChart (x : S) : OpenPartialHomeomorph S ℂ :=
  (chartAt ℂ x).trans ((shift x).trans (d.discChart x))

theorem newChart_apply (x y : S) :
    d.newChart x y = d.sol x (chartAt ℂ x y - centre x) := by
  change d.sol x (chartAt ℂ x y + -centre x) = _
  rw [sub_eq_add_neg]

theorem mem_newChart_source (x : S) : x ∈ (d.newChart x).source := by
  simp only [newChart, OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage,
    mem_chart_source, true_and]
  simp [shift, discChart, centre, unitDisc]

theorem mem_newChart_source_iff (x p : S) :
    p ∈ (d.newChart x).source ↔ p ∈ (chartAt ℂ x).source ∧ chartAt ℂ x p - centre x ∈ unitDisc := by
  simp only [newChart, OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage, shift,
    Homeomorph.toOpenPartialHomeomorph_source, mem_univ, true_and, discChart_source,
    OpenPartialHomeomorph.coe_trans, Function.comp_apply, Homeomorph.toOpenPartialHomeomorph_apply,
    Homeomorph.coe_addRight, sub_eq_add_neg]

/-! ### Transitions -/

/-- The planar transition `τ u = e_y (e_x⁻¹ (u + c_x)) - c_y` between translated charts. -/
def tau (x y : S) (u : ℂ) : ℂ := chartAt ℂ y ((chartAt ℂ x).symm (u + centre x)) - centre y

/-- The domain of `τ` inside the unit disc. -/
def tauDomain (x y : S) : Set ℂ :=
  (unitDisc ∩ (fun u => u + centre x) ⁻¹'
    chartDomain (chartAt ℂ x) (chartAt ℂ y) (id : S → S)) ∩ tau x y ⁻¹' unitDisc

theorem continuousOn_tau (x y : S) :
    ContinuousOn (tau x y) ((fun u => u + centre x) ⁻¹'
      chartDomain (chartAt ℂ x) (chartAt ℂ y) (id : S → S)) := by
  have h1 : ContinuousOn (chartAt ℂ y ∘ (chartAt ℂ x).symm)
      (chartDomain (chartAt ℂ x) (chartAt ℂ y) (id : S → S)) :=
    ((chartAt ℂ x).symm ≫ₕ chartAt ℂ y).continuousOn
  exact (h1.comp (continuous_id.add continuous_const).continuousOn (fun u hu => hu)).sub continuousOn_const

theorem isOpen_tauDomain (x y : S) : IsOpen (tauDomain x y) := by
  have hO : IsOpen ((fun u => u + centre x) ⁻¹'
      chartDomain (chartAt ℂ x) (chartAt ℂ y) (id : S → S)) :=
    (isOpen_chartDomain continuous_id _ _).preimage (continuous_id.add continuous_const)
  exact (continuousOn_tau x y).mono inter_subset_right |>.isOpen_inter_preimage
    (Metric.isOpen_ball.inter hO) Metric.isOpen_ball

theorem tauDomain_subset (x y : S) : tauDomain x y ⊆ unitDisc := fun _ hu => hu.1.1

variable [IsManifold 𝓘(ℂ) 1 S]

theorem isConformalOnto_tau (x y : S) :
    IsConformalOnto (tau x y) (tauDomain x y) (tau x y '' tauDomain x y) := by
  have hT := isConformalOnto_transition (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) x)
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) y)
  refine ⟨fun u hu => ?_, fun u hu v hv huv => ?_, rfl⟩
  · have h1 : DifferentiableAt ℂ (chartExpr (chartAt ℂ x) (chartAt ℂ y) (id : S → S))
        (u + centre x) :=
      hT.1.differentiableAt ((isOpen_chartDomain continuous_id _ _).mem_nhds hu.1.2)
    have h2 : DifferentiableAt ℂ (fun u => chartExpr (chartAt ℂ x) (chartAt ℂ y) (id : S → S)
        (u + centre x) - centre y) u :=
      (h1.comp u (differentiableAt_id.add_const _)).sub_const _
    exact h2.differentiableWithinAt
  · have h1 : chartExpr (chartAt ℂ x) (chartAt ℂ y) (id : S → S) (u + centre x) =
        chartExpr (chartAt ℂ x) (chartAt ℂ y) (id : S → S) (v + centre x) := by
      have := huv
      simp only [tau, sub_left_inj] at this
      exact this
    have := hT.2.1 hu.1.2 hv.1.2 h1
    exact add_right_cancel this

theorem deriv_tau (x y : S) (u : ℂ) :
    deriv (tau x y) u = deriv (chartAt ℂ y ∘ (chartAt ℂ x).symm) (u + centre x) := by
  have h : tau x y = fun u => (chartAt ℂ y ∘ (chartAt ℂ x).symm) (u + centre x) - centre y := rfl
  rw [h, deriv_sub_const, deriv_comp_add_const]

/-- **The dilatation identity** on the domain of `τ`. -/
theorem ae_complexDilatation_sol_eq (x y : S) :
    ∀ᵐ u ∂volume, u ∈ tauDomain x y →
      complexDilatation (d.sol x) u = complexDilatation (d.sol y) (tau x y u) *
        (conj (deriv (tau x y) u) / deriv (tau x y) u) := by
  have hτ := isConformalOnto_tau x y
  have hτK : IsKQC (tau x y) (tauDomain x y) 1 := isKQC_one_of_conformal (isOpen_tauDomain x y) hτ
  -- the compatibility law, translated
  have hc : ∀ᵐ u ∂volume, u + centre x ∈ ((chartAt ℂ x).symm ≫ₕ chartAt ℂ y).source →
      d.μ x (u + centre x) = d.μ y ((chartAt ℂ y ∘ (chartAt ℂ x).symm) (u + centre x)) *
        (conj (deriv (chartAt ℂ y ∘ (chartAt ℂ x).symm) (u + centre x)) /
          deriv (chartAt ℂ y ∘ (chartAt ℂ x).symm) (u + centre x)) :=
    (measurePreserving_add_right volume (centre x)).quasiMeasurePreserving.ae (d.compat x y)
  -- the solution at `y`, pulled back through `τ`
  have hy : ∀ᵐ u ∂volume, u ∈ tauDomain x y →
      complexDilatation (d.sol y) (tau x y u) = d.discCoeff y (tau x y u) := by
    refine ae_comp_of_isKQC (p := fun v => complexDilatation (d.sol y) v = d.discCoeff y v) hτK ?_
    filter_upwards [d.ae_complexDilatation_sol y] with v hv hvD
    obtain ⟨u, hu, rfl⟩ := hvD
    exact hv hu.2
  filter_upwards [d.ae_complexDilatation_sol x, hc, hy] with u h1 h2 h3 hu
  rw [h1 (tauDomain_subset x y hu), h3 hu, deriv_tau, discCoeff, discCoeff]
  have h4 := h2 hu.1.2
  rw [h4]
  congr 2
  simp [tau]

/-- **Holomorphic transitions** in the planar form. -/
theorem differentiableOn_sol_comp_tau (x y : S) :
    DifferentiableOn ℂ (d.sol y ∘ tau x y ∘ invFunOn (d.sol x) (tauDomain x y))
      (d.sol x '' tauDomain x y) := by
  have hτ := isConformalOnto_tau x y
  exact differentiableOn_comp_conformal_comp_invFunOn
    (t3b_isKQC_restrict (d.isKQC_sol x) (isOpen_tauDomain x y) (tauDomain_subset x y))
    (d.isKQC_sol y) hτ.1 hτ.2.1 (fun _ ⟨_, hu, h⟩ => h ▸ hu.2) (d.ae_complexDilatation_sol_eq x y)

/-- The transitions of the new atlas are holomorphic. -/
theorem differentiableOn_newChart_transition (x y : S) :
    DifferentiableOn ℂ ((d.newChart x).symm ≫ₕ d.newChart y)
      ((d.newChart x).symm ≫ₕ d.newChart y).source := by
  have key : ∀ v ∈ ((d.newChart x).symm ≫ₕ d.newChart y).source, ∃ u ∈ tauDomain x y,
      d.sol x u = v ∧ ((d.newChart x).symm ≫ₕ d.newChart y) v = d.sol y (tau x y u) := by
    intro v hv
    rw [OpenPartialHomeomorph.trans_source] at hv
    obtain ⟨hvt, hvy⟩ := hv
    rw [OpenPartialHomeomorph.symm_source] at hvt
    set p := (d.newChart x).symm v with hp
    have hpx : p ∈ (d.newChart x).source := (d.newChart x).map_target hvt
    have hvp : d.newChart x p = v := (d.newChart x).right_inv hvt
    obtain ⟨hpxs, hux⟩ := (d.mem_newChart_source_iff x p).1 hpx
    obtain ⟨hpys, huy⟩ := (d.mem_newChart_source_iff y p).1 hvy
    have hpu : (chartAt ℂ x).symm (chartAt ℂ x p - centre x + centre x) = p := by
      rw [sub_add_cancel, (chartAt ℂ x).left_inv hpxs]
    have htau : tau x y (chartAt ℂ x p - centre x) = chartAt ℂ y p - centre y := by
      simp only [tau, hpu]
    refine ⟨chartAt ℂ x p - centre x, ⟨⟨hux, ?_⟩, ?_⟩, ?_, ?_⟩
    · show chartAt ℂ x p - centre x + centre x ∈ (chartAt ℂ x).target ∩
        (chartAt ℂ x).symm ⁻¹' (id ⁻¹' (chartAt ℂ y).source)
      rw [sub_add_cancel]
      exact ⟨(chartAt ℂ x).map_source hpxs, by
        simp only [mem_preimage, id_eq, (chartAt ℂ x).left_inv hpxs]; exact hpys⟩
    · show tau x y (chartAt ℂ x p - centre x) ∈ unitDisc
      rw [htau]; exact huy
    · rw [← hvp, newChart_apply]
    · rw [htau, OpenPartialHomeomorph.coe_trans, Function.comp_apply, ← hp, newChart_apply]
  have hinj : InjOn (d.sol x) (tauDomain x y) :=
    (d.isHomeomorphOnto_sol x).2.1.mono (tauDomain_subset x y)
  have hsub : ((d.newChart x).symm ≫ₕ d.newChart y).source ⊆ d.sol x '' tauDomain x y := by
    intro v hv
    obtain ⟨u, hu, hv', -⟩ := key v hv
    exact ⟨u, hu, hv'⟩
  refine ((d.differentiableOn_sol_comp_tau x y).mono hsub).congr fun v hv => ?_
  obtain ⟨u, hu, rfl, hval⟩ := key v hv
  rw [hval, Function.comp_apply, Function.comp_apply, hinj.leftInvOn_invFunOn hu]

/-- The new atlas is holomorphic: `C^ω` transitions. -/
theorem contDiffOn_newChart_transition (x y : S) :
    ContDiffOn ℂ ω ((d.newChart x).symm ≫ₕ d.newChart y)
      ((d.newChart x).symm ≫ₕ d.newChart y).source := by
  have ho := ((d.newChart x).symm ≫ₕ d.newChart y).open_source
  exact ((d.differentiableOn_newChart_transition x y).analyticOnNhd ho).contDiffOn
    ho.uniqueDiffOn

end BeltramiData

/-- `S` with the complex structure of `d`. -/
def BeltramiSurface {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S]
    (_d : BeltramiData S) : Type u := S

namespace BeltramiSurface

variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] (d : BeltramiData S)

instance : TopologicalSpace (BeltramiSurface d) := ‹TopologicalSpace S›

noncomputable instance instChartedSpace : ChartedSpace ℂ (BeltramiSurface d) where
  atlas := range d.newChart
  chartAt := d.newChart
  mem_chart_source := d.mem_newChart_source
  chart_mem_atlas x := mem_range_self x

instance instIsManifold [IsManifold 𝓘(ℂ) 1 S] : IsManifold 𝓘(ℂ) ω (BeltramiSurface d) := by
  apply isManifold_of_contDiffOn
  rintro e e' ⟨x, rfl⟩ ⟨y, rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, preimage_id,
    inter_univ, Function.id_comp, Function.comp_id]
  have ho := ((d.newChart x).symm ≫ₕ d.newChart y).open_source
  exact ((d.differentiableOn_newChart_transition x y).analyticOnNhd ho).contDiffOn
    ho.uniqueDiffOn

/-- The identity `S → BeltramiSurface d`. -/
def toSurface : S ≃ₜ BeltramiSurface d := Homeomorph.refl S

end BeltramiSurface

end Thurston

end
