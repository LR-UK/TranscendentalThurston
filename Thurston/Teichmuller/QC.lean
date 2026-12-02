module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import TauCeti.Analysis.Normed.Operator.ComplexLinearPart
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import LiZhongQC.Ch01.S07_GeometricDefinition

@[expose] public section

/-! # Quasiconformal maps between Riemann surfaces

For §2 of the manuscript we need quasiconformal markings `S → X` and the condition that a marking
is conformal almost everywhere on the exterior `S ∖ W`. Maintainer decision (2026-11-25): use
whichever definition needs the least work, here the planar geometric definition in charts.

* A homeomorphism `f : X ≃ₜ Y` of spaces modelled on `ℂ` is `K`-**quasiconformal** if every local
  expression `φ_{f x} ∘ f ∘ φ_x⁻¹` in the preferred charts is `K`-quasiconformal on its natural
  domain in the **geometric** sense of Li–Zhong §7 (`LiZhongQC.IsKQC`, Pfluger–Ahlfors: moduli of
  quadrilaterals are distorted by at most `K`). Composition and inversion are Li–Zhong
  Theorems 7.1–7.2.
* A map `u` of an open set `Ω ⊆ ℂ` is `k`-**quasiregular** in the **analytic** sense
  (`IsQuasiregularOn`, `0 ≤ k < 1`) if it is continuous and in `W^{1,2}_loc(Ω)`, with
  `|∂̄u| ≤ k |∂u|` almost everywhere. The weak derivative is Tau Ceti's `TauCeti.HasWeakFDerivOn`
  (integration by parts against test functions). `∂u` and `∂̄u` are the complex-linear and
  complex-antilinear parts of the real derivative (`ContinuousLinearMap.complexLinearPart`,
  `complexAntilinearPart`). Geometric `K`-QC maps are `(K-1)/(K+1)`-quasiregular:
  `Thurston.isQuasiregularOn_of_isKQC`.
* `f` is **conformal almost everywhere on `E ⊆ X`** if in every chart the antilinear part of the weak
  derivative vanishes almost everywhere on the chart image of `E`.

Only the preferred charts `chartAt ℂ x` are used. On a Riemann surface the conditions do not depend
on this choice: holomorphic changes of chart preserve them, a fact proved later. No theorem in this
file depends on the choice. Planar quasiconformal maps in the literature are often required only
to be `ACL`; for homeomorphisms with `|∂̄u| ≤ k |∂u|` this is equivalent to `W^{1,2}_loc`.
-/

open Set MeasureTheory TopologicalSpace Filter
open scoped Topology

namespace Thurston

/-- `u` is `k`-quasiregular on the open set `Ω ⊆ ℂ`: continuous, in `W^{1,2}_loc(Ω)`, and
`|∂̄u| ≤ k |∂u|` almost everywhere on `Ω`. -/
def IsQuasiregularOn (k : ℝ) (Ω : Set ℂ) (u : ℂ → ℂ) : Prop :=
  ∃ hΩ : IsOpen Ω, ContinuousOn u Ω ∧ ∃ D : ℂ → ℂ →L[ℝ] ℂ,
    TauCeti.HasWeakFDerivOn volume ⟨Ω, hΩ⟩ u D ∧
    LocallyIntegrableOn (fun z => ‖D z‖ ^ 2) Ω volume ∧
    ∀ᵐ z ∂(volume.restrict Ω), ‖(D z).complexAntilinearPart‖ ≤ k * ‖(D z).complexLinearPart‖

/-- The weak derivative of `u` on the open set `Ω` is complex-linear almost everywhere on
`Ω ∩ E`: `u` is conformal almost everywhere on `E`. -/
def IsConformalAEOnPlane (Ω E : Set ℂ) (u : ℂ → ℂ) : Prop :=
  ∃ hΩ : IsOpen Ω, ∃ D : ℂ → ℂ →L[ℝ] ℂ, TauCeti.HasWeakFDerivOn volume ⟨Ω, hΩ⟩ u D ∧
    ∀ᵐ z ∂(volume.restrict (Ω ∩ E)), (D z).complexAntilinearPart = 0

/-- A holomorphic map is `0`-quasiregular. -/
theorem isQuasiregularOn_zero_of_differentiableOn {Ω : Set ℂ} (hΩ : IsOpen Ω) {u : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u Ω) : IsQuasiregularOn 0 Ω u := by
  have hr : ContDiffOn ℝ 1 u Ω := (hu.contDiffOn hΩ).restrict_scalars ℝ
  refine ⟨hΩ, hu.continuousOn, fderiv ℝ u, hr.hasWeakFDerivOn_fderiv (Ω := ⟨Ω, hΩ⟩), ?_, ?_⟩
  · exact ((hr.continuousOn_fderiv_of_isOpen hΩ le_rfl).norm.pow 2).locallyIntegrableOn
      hΩ.measurableSet
  · refine (ae_restrict_iff' hΩ.measurableSet).2 (Eventually.of_forall fun z hz => ?_)
    have hd : HasFDerivAt u ((fderiv ℂ u z).restrictScalars ℝ) z :=
      ((hu z hz).differentiableAt (hΩ.mem_nhds hz)).hasFDerivAt.restrictScalars ℝ
    rw [hd.fderiv, ContinuousLinearMap.complexAntilinearPart_restrictScalars]
    simp

/-- A holomorphic map is conformal almost everywhere on every set. -/
theorem isConformalAEOnPlane_of_differentiableOn {Ω : Set ℂ} (hΩ : IsOpen Ω) {u : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u Ω) (E : Set ℂ) : IsConformalAEOnPlane Ω E u := by
  have hr : ContDiffOn ℝ 1 u Ω := (hu.contDiffOn hΩ).restrict_scalars ℝ
  refine ⟨hΩ, fderiv ℝ u, hr.hasWeakFDerivOn_fderiv (Ω := ⟨Ω, hΩ⟩), ?_⟩
  have h : ∀ᵐ z ∂(volume.restrict Ω), (fderiv ℝ u z).complexAntilinearPart = 0 := by
    refine (ae_restrict_iff' hΩ.measurableSet).2 (Eventually.of_forall fun z hz => ?_)
    have hd : HasFDerivAt u ((fderiv ℂ u z).restrictScalars ℝ) z :=
      ((hu z hz).differentiableAt (hΩ.mem_nhds hz)).hasFDerivAt.restrictScalars ℝ
    rw [hd.fderiv, ContinuousLinearMap.complexAntilinearPart_restrictScalars]
  exact ae_restrict_of_ae_restrict_of_subset inter_subset_left h

section Surface

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y]
  [ChartedSpace ℂ Y]

/-- The local expression `φ_{f x} ∘ f ∘ φ_x⁻¹` of `f` at `x` in the preferred charts. -/
noncomputable def localExpr (f : X → Y) (x : X) : ℂ → ℂ :=
  chartAt ℂ (f x) ∘ f ∘ (chartAt ℂ x).symm

/-- The natural domain of `localExpr f x`: the points of the chart at `x` that `f` maps into the
chart at `f x`. It is open when `f` is continuous. -/
noncomputable def localDomain (f : X → Y) (x : X) : Set ℂ :=
  (chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' (f ⁻¹' (chartAt ℂ (f x)).source)

theorem isOpen_localDomain {f : X → Y} (hf : Continuous f) (x : X) :
    IsOpen (localDomain f x) :=
  (chartAt ℂ x).isOpen_inter_preimage_symm ((chartAt ℂ (f x)).open_source.preimage hf)

/-- `f` is a `K`-quasiconformal homeomorphism (`K ≥ 1`), in the geometric sense of
Pfluger–Ahlfors: every local expression in the preferred charts is `K`-quasiconformal on its
natural domain (`LiZhongQC.IsKQC`: it distorts moduli of quadrilaterals by at most `K`). Analytic
consequences (`W^{1,2}_loc`, `|∂̄| ≤ (K-1)/(K+1) |∂|` a.e.) are in
`Thurston.isQuasiregularOn_of_isKQC`. -/
def IsKQuasiconformal (K : ℝ) (f : X ≃ₜ Y) : Prop :=
  1 ≤ K ∧ ∀ x, LiZhongQC.IsKQC (localExpr f x) (localDomain f x) K

/-- `f` is a quasiconformal homeomorphism. -/
def IsQuasiconformal (f : X ≃ₜ Y) : Prop :=
  ∃ K, IsKQuasiconformal K f

/-- `f` is conformal almost everywhere on `E ⊆ X`: in every chart the antilinear part of the
weak derivative of the local expression vanishes almost everywhere on the chart image of `E`. -/
def IsConformalAEOn (f : X → Y) (E : Set X) : Prop :=
  ∀ x, IsConformalAEOnPlane (localDomain f x) ((chartAt ℂ x).symm ⁻¹' E) (localExpr f x)

/-- The local expressions of the identity are the identity on their domains. -/
theorem localExpr_refl_eqOn (x : X) :
    EqOn (localExpr (Homeomorph.refl X) x) id (localDomain (Homeomorph.refl X) x) :=
  fun _ hz => (chartAt ℂ x).right_inv hz.1

/-- The identity is `1`-quasiconformal. -/
theorem isKQuasiconformal_refl : IsKQuasiconformal 1 (Homeomorph.refl X) := by
  refine ⟨le_rfl, fun x => ?_⟩
  have hΩ := isOpen_localDomain (Homeomorph.refl X).continuous x
  refine LiZhongQC.isKQC_one_of_conformal hΩ ⟨?_, ?_, rfl⟩
  · exact differentiableOn_id.congr (localExpr_refl_eqOn x)
  · intro z hz w hw hzw
    rwa [localExpr_refl_eqOn x hz, localExpr_refl_eqOn x hw] at hzw

theorem isQuasiconformal_refl : IsQuasiconformal (Homeomorph.refl X) :=
  ⟨1, isKQuasiconformal_refl⟩

end Surface

end Thurston
