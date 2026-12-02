module

public import Thurston.Proof.CylinderPathVariation
public import Thurston.Proof.CylindricalCrossingCount
public import Thurston.Proof.LoopLevelIntersections
public import Thurston.Foliation.Basic

@[expose] public section

open Set Filter Topology MeasureTheory LiZhongQC TauCeti
open scoped ENNReal Manifold ContDiff Interval unitInterval

namespace Thurston.FlatCylChart

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {q : X → ℂ → ℂ}
  (D : FlatCylChart q)

/-- The number of essential intersections times a compact height
band's width is bounded by the sum of its transverse variations. -/
theorem height_band_mul_loopInt_le
    (β : C(Circle, X)) {c : ℝ} (hc : c ∈ Ioo 0 D.w)
    {ι : Type*} [Fintype ι] (a b : ι → ℝ) (f : ι → ℝ → ℝ)
    (hI : ∀ i, a i < b i) (hF : ∀ i, ContDiffOn ℝ 1 (f i) (Icc (a i) (b i)))
    {u v : ℝ} (hu : 0 < u) (hv : v < D.w)
    (hCover : ∀ z : Circle, β z ∈ D.annulus.image → D.height (β z) ∈ Ioo u v →
      ∃ (i : ι) (s : I), (s : ℝ) ∈ Icc (a i) (b i) ∧ unitToCircle s = z ∧
        f i s = D.height (β z)) :
    ENNReal.ofReal (v - u) * (loopInt (D.levelCore c hc) β : ℝ≥0∞) ≤
      ∑ i, ENNReal.ofReal (∫ s in a i..b i, |deriv (f i) s|) := by
  apply ofReal_width_mul_le_sum_variations_of_fibre_count a b f hI hF
  filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with t ht
  have hT : t ∈ Ioo 0 D.w := ⟨hu.trans ht.1, ht.2.trans hv⟩
  let γ := D.levelCore t hT
  have hHom : γ.Homotopic (D.levelCore c hc) := D.annulus.radialLoop_homotopic
    (D.heightRadius_mem hT) (D.heightRadius_mem hc)
  have hGeometric : loopInt (D.levelCore c hc) β ≤
      {p : Circle × Circle | γ p.1 = β p.2}.encard := by
    rw [← loopInt_congr (Or.inl hHom) (UnorientedHomotopic.refl β)]
    unfold loopInt
    exact iInf_le_of_le γ (iInf_le_of_le (UnorientedHomotopic.refl γ)
      (iInf_le_of_le β (iInf_le _ (UnorientedHomotopic.refl β))))
  have hFibre : {p : Circle × Circle | γ p.1 = β p.2}.encard ≤
      ∑ i, (Icc (a i) (b i) ∩ f i ⁻¹' {t}).encard := by
    apply loop_intersections_encard_le_sum_fibre_encards γ β (D.levelCore_injective hT)
    intro z hz
    change β z ∈ range (D.levelCore t hT) at hz
    rw [D.range_levelCore hT] at hz
    obtain ⟨i, s, hS, hPhase, hVal⟩ := hCover z hz.1 (hz.2.symm ▸ ht)
    exact ⟨i, s, hS, hPhase, hVal.trans hz.2⟩
  calc
    _ ≤ (ENat.toENNRealRingHom (∑ i, (Icc (a i) (b i) ∩ f i ⁻¹' {t}).encard)) :=
      ENat.toENNReal_le.2 (hGeometric.trans hFibre)
    _ = _ := map_sum ENat.toENNRealRingHom _ _

end Thurston.FlatCylChart

