module

public import Thurston.Levy.RoundCapArgumentPrinciple
public import TauCeti.Analysis.Contour.Winding.UnboundedComponent

@[expose] public section

/-! # Divisor winding in a planar coordinate -/

open Set Metric Complex Topology TauCeti unitInterval
open scoped Interval

noncomputable section
namespace Thurston

/-- Identify coefficient winding along a closed smooth parametrisation
with the integer degree of its nonvanishing loop. -/
theorem windingNumber_eq_nonzeroLoopDegree_of_parametrisation
    {φ : ℝ → ℂ} (hφ : ContDiffOn ℝ 1 φ (Icc 0 1))
    (q : C(Circle, {z : ℂ // z ≠ 0}))
    (hq : ∀ t : I, (q (Circle.expLoop t) : ℂ) = φ t) :
    Contour.windingNumber φ 0 1 0 = (nonzeroLoopDegree q : ℂ) := by
  have hclosed : φ 0 = φ 1 := by
    calc
      φ 0 = (q (Circle.expLoop 0) : ℂ) := (hq 0).symm
      _ = (q (Circle.expLoop 1) : ℂ) := by rw [Circle.expLoop.source, Circle.expLoop.target]
      _ = φ 1 := hq 1
  let γ : Path (φ 0) (φ 0) :=
    { toFun := fun t => φ t
      continuous_toFun := hφ.continuousOn.domRestrict
      source' := rfl
      target' := hclosed.symm }
  have heq : EqOn γ.extend φ (Icc 0 1) :=
    fun _ ht => Path.extend_apply γ ht
  have hdiff : IsPiecewiseC1On γ.extend 0 1 := by
    apply (IsPiecewiseC1On.of_contDiffOn (by
      simpa only [uIcc_of_le zero_le_one] using hφ)).congr
    simpa only [uIcc_of_le zero_le_one] using heq
  let d := Circle.expLoop.map (nonzeroLoopDirection q).continuous
  have hdeg := Contour.windingNumber_eq_degree_of_eq_div_norm γ d hdiff
    (fun t => by change φ t ≠ 0; rw [← hq t]; exact (q (Circle.expLoop t)).2)
    (fun t => by
      change (nonzeroLoopDirection q (Circle.expLoop t) : ℂ) =
        (φ t - 0) / (‖φ t - 0‖ : ℂ)
      rw [coe_nonzeroLoopDirection, hq t, sub_zero])
  rw [Contour.windingNumber_congr_curve (heq.mono (by
    rw [uIoo_of_le zero_le_one]
    exact Ioo_subset_Icc_self))] at hdeg
  exact hdeg

/-- The argument principle for a smooth boundary in one planar chart.
The signed winding of the boundary weights the order at each point. -/
theorem nonzeroLoopDegree_eq_weighted_orders_of_planar_boundary
    {γ : ℝ → ℂ} {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hγ : ContDiffOn ℝ 1 γ (Icc 0 1)) (hclosed : γ 0 = γ 1)
    (hγU : MapsTo γ (Icc 0 1) U) (P : Finset ℂ) (ord : ℂ → ℤ)
    (hγoff : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∉ P)
    (hnull : Contour.IsNullHomologous γ 0 1 U)
    (hoff : ∀ w ∈ U, w ∉ P → AnalyticAt ℂ g w ∧ g w ≠ 0)
    (hmero : ∀ w ∈ P, w ∈ U → MeromorphicAt g w)
    (hord : ∀ w ∈ P, w ∈ U → meromorphicOrderAt g w = (ord w : WithTop ℤ))
    (q : C(Circle, {z : ℂ // z ≠ 0})) (hq : ∀ t : I, (q (Circle.expLoop t) : ℂ) = g (γ t)) :
    (nonzeroLoopDegree q : ℂ) = ∑ w ∈ P, Contour.windingNumber γ 0 1 w * (ord w : ℂ) := by
  have hg : ContDiffOn ℝ 1 g (γ '' Icc 0 1) := fun _ ⟨t, ht, he⟩ => by
    subst he
    exact ((hoff _ (hγU ht) (hγoff _ ht)).1.restrictScalars.contDiffAt).contDiffWithinAt
  have hcg := hg.comp hγ (mapsTo_image _ _)
  have hp := argumentPrinciple_windingNumber hU hoff hmero hord
    (IsPiecewiseC1On.of_contDiffOn (by simpa only [uIcc_of_le zero_le_one] using hγ))
    (fun _ ht => hγU (by rwa [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht)) hclosed
    (fun _ ht hw => hγoff _ (by rwa [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht) hw) hnull
  rwa [windingNumber_eq_nonzeroLoopDegree_of_parametrisation hcg q hq] at hp

end Thurston
