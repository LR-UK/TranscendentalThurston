module

public import Thurston.Levy.CollarSurfaceArea
public import Thurston.Levy.CollarAreaConcentration
public import Thurston.Levy.MaximalCollarCylinder

@[expose] public section

/-! # The collar estimate in the approximating marked surfaces -/

open Set Filter MeasureTheory Topology LiZhongQC
open scoped ENNReal ContDiff Manifold

noncomputable section

namespace Thurston

/-- On an actual sequence of mapped collars, the flat area omitted by
the long flat cylinders and fixed end bands is arbitrarily small. -/
theorem exists_end_width_eventually_surface_collar_omitted_area_lt
    {Y : ℕ → Type*} [∀ n, TopologicalSpace (Y n)] [∀ n, ChartedSpace ℂ (Y n)]
    [∀ n, IsManifold 𝓘(ℂ) ω (Y n)] [∀ n, SecondCountableTopology (Y n)]
    [∀ n, Nonempty (Y n)] [∀ n, T2Space (Y n)] [∀ n, MeasurableSpace (Y n)] [∀ n, BorelSpace (Y n)]
    (q : (n : ℕ) → Y n → ℂ → ℂ) (hq : ∀ n, IsHolQuadDiff (q n))
    (B : (n : ℕ) → ConfAnnulus (Y n)) (L : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    (hB : ∀ n, (B n).dom = annulus 1 (Real.exp (L n)))
    (Φ : ℕ → ℂ → ℂ) (a : ℕ → ℂ) {C δ : ℝ} (hC : 0 ≤ C)
    (hΦ : ∀ n, ∀ z ∈ (B n).dom, pbQD (q n) (B n).e z z = Φ n z / z ^ 2)
    (hMode : Tendsto (fun n => L n * ‖a n‖) atTop (𝓝 δ))
    (hΦhol : ∀ᶠ n in atTop, DifferentiableOn ℂ (Φ n ∘ Complex.exp) (Thurston.strip 0 (L n)))
    (herror : ∀ᶠ n in atTop, ∀ w : ℂ, 1 ≤ w.re → 1 ≤ L n - w.re →
      ‖Φ n (Complex.exp w) - a n‖ ≤ C * (Real.exp (-w.re) + Real.exp (-(L n - w.re))))
    {K₀ : ℝ≥0∞} (hK₀ : K₀ ≠ ⊤)
    (hP : ∀ n, ∃ (x : ℕ → Y n) (P : ℕ → Set (Y n)), IsChartPartition _ x P)
    (hfin : ∀ n, densityArea (flatDensity (q n) univ) ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ᶠ n in atTop,
      quadAreaMeasure (q n)
        ((B n).e '' annulus (Real.exp T) (Real.exp (L n - T)) \
          longMaximalFlatCylinderRegion (q n) K₀) < ENNReal.ofReal ε := by
  let U (n : ℕ) := longMaximalFlatCylinderRegion (q n) K₀
  let S (n : ℕ) := (B n).e ⁻¹' U n
  have hU (n : ℕ) : MeasurableSet ((B n).e ⁻¹' U n ∩ (B n).dom) := by
    rw [inter_comm]
    exact ((B n).continuousOn_e.isOpen_inter_preimage (isOpen_annulus _ _)
      (isOpen_longMaximalFlatCylinderRegion (q n) K₀)).measurableSet
  have hS (n : ℕ) (E : ConfAnnulus ℂ) (c : ℂ) (hc : c ≠ 0) (hmod : K₀ < E.mod)
      (hEin : E.e '' E.dom ⊆ annulus 1 (Real.exp (L n)))
      (hcoeff : ∀ z ∈ E.dom, Φ n (E.e z) / E.e z ^ 2 * deriv E.e z ^ 2 = c / z ^ 2) :
      E.e '' E.dom ⊆ S n := by
    have hE : E.image ⊆ (B n).dom := by rw [hB]; exact hEin
    obtain ⟨D, hDim, hDmod⟩ := (B n).exists_flatCylChart_of_mapped_collar (hq n) E hE hc
      (fun z hz => by rw [hΦ n _ (hE (mem_image_of_mem _ hz))]; exact hcoeff z hz)
    have hv : ‖(‖c‖ : ℂ) / c‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.2 hc)]
    obtain ⟨x, P, hPₙ⟩ := hP n
    have hDU := FlatCylChart.image_subset_longMaximalFlatCylinderRegion (hq n) hv D
      (hDmod.symm ▸ hmod) hPₙ (hfin n)
    intro z hz
    exact hDU (hDim.symm ▸ mem_image_of_mem _ hz)
  obtain ⟨T, hT, hTarea⟩ :=
    exists_end_width_eventually_collar_omitted_area_lt L hL Φ a hC hMode hΦhol herror hK₀ S hS hε
  refine ⟨T, hT, hTarea.mono fun n hn => ?_⟩
  have hsub : annulus (Real.exp T) (Real.exp (L n - T)) ⊆ (B n).dom := by
    rw [hB]
    exact annulus_subset_annulus (Real.one_le_exp (by linarith))
      (Real.exp_le_exp.2 (by linarith))
  rw [quadAreaMeasure_collar_omitted_eq (hq n) (B n) (Φ n) (hΦ n)
    (isOpen_annulus _ _).measurableSet hsub (hU n)]
  exact hn

end Thurston
