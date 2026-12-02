module

public import Thurston.Analysis.DensityMidpointL2
public import Thurston.Analysis.ReferenceTransverseDensity
public import Thurston.Analysis.TransportedQuadraticArea
public import Thurston.Analysis.TotalVariation

@[expose] public section

/-! # The two-time total-variation estimate on marked surfaces -/

open Set Filter MeasureTheory LiZhongQC
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

variable {S Y : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] {A : Finset S}

/-- With the transverse-length calibration for the same foliation at the two
times, the actual transported quadratic areas satisfy the manuscript's
variation bound. The bound uses energy at the two times and any common upper
bound on the later energy. -/
theorem integral_abs_sub_le_markedTwoTimeVariation (m : MarkedStructure S)
    (G : SimpleClass A → ℝ≥0∞)
    {h : puncturedOpens (m.markImage A) ≃ₜ Y} {s t : ℝ}
    (hh : IsKQuasiconformal (Real.exp (2 * (t - s))) h)
    {r : puncturedOpens (m.markImage A) → ℂ → ℂ} (hr : IsHolQuadDiff r)
    {q : Y → ℂ → ℂ} (hq : IsHolQuadDiff q)
    (hrf : quadDiffNorm r ≠ ⊤) (hqf : quadDiffNorm q ≠ ⊤)
    (hrnorm : normSq m G = quadDiffNorm r)
    (hrcal : ∀ (β : CurveRep A) (D : ConfAnnulus (puncturedOpens (m.markImage A))),
      D.HasCore ((m.puncturedMarking A : C(_, _)).comp β.loop) →
      ∀ u ∈ Ioo (Real.log D.r₁) (Real.log D.r₂),
        LocallyACCircle D.e u → G (Quotient.mk _ β) ≤ transverseLogCircleLength r D.e u)
    (hqcal : ∀ (β : CurveRep A) (D : ConfAnnulus (puncturedOpens (m.markImage A))),
      D.HasCore ((m.puncturedMarking A : C(_, _)).comp β.loop) →
      ∀ u ∈ Ioo (Real.log D.r₁) (Real.log D.r₂),
        LocallyACCircle (h ∘ D.e) u → G (Quotient.mk _ β) ≤ transverseLogCircleLength q (h ∘ D.e) u)
    [SecondCountableTopology (puncturedOpens (m.markImage A))]
    [Nonempty (puncturedOpens (m.markImage A))]
    {x : ℕ → puncturedOpens (m.markImage A)} {P : ℕ → Set (puncturedOpens (m.markImage A))}
    (hP : IsChartPartition _ x P) (hQ : IsChartPartition Y (h ∘ x) (fun i => h '' P i))
    (hdom : ∀ i, chartAt ℂ (x i) '' P i ⊆ MS.pairDomain h (x i) (h (x i)))
    {E : ℝ} (hE : Real.exp (2 * t) * (quadDiffNorm q).toReal ≤ E) :
    let μ := chartPartitionMeasure x P
    let Es := Real.exp (2 * s) * (quadDiffNorm r).toReal
    let Et := Real.exp (2 * t) * (quadDiffNorm q).toReal
    ∫ p, |Real.exp (2 * t) * (transportedQuadraticArea q h (x p.1) (h (x p.1)) p.2).toReal -
      Real.exp (2 * s) * (transversePullbackDensity r id (x p.1) p.2).toReal ^ 2| ∂μ ≤
      (Et - Es) + 2 * Real.sqrt (2 * E * (Et - Es)) := by
  intro μ Es Et
  let ρ := transversePullbackDensity r id
  let B := transversePullbackDensity q h
  have hρ : IsDensityFamily ρ := isDensityFamily_transversePullbackDensity hr continuous_id
  have hB : IsDensityFamily B := isDensityFamily_transversePullbackDensity hq h.continuous
  have hρexact := isExactDensityFamily_transversePullbackDensity r id
  have hBexact := isExactDensityFamily_transversePullbackDensity q h
  have hρarea : densityArea ρ = quadDiffNorm r := densityArea_transversePullback_id hr hP
  have hρfin : densityArea ρ ≠ ⊤ := hρarea.symm ▸ hrf
  have hBfin : densityArea B ≠ ⊤ :=
    (lt_of_le_of_lt (densityArea_transversePullback_le hh hq)
      (ENNReal.mul_ne_top ENNReal.ofReal_lt_top.ne hqf).lt_top).ne
  have hmin : densityArea ρ ≤ densityArea (fun u z => (2 : ℝ≥0∞)⁻¹ * (ρ u z + B u z)) := by
    rw [hρarea, ← hrnorm]
    apply normSq_le_densityArea_of_annular_lengths m G
      (isDensityFamily_midpoint hρ hB) (isExactDensityFamily_midpoint hρexact hBexact) hP
    intro β D hD
    have h₁ : D.AEParallelLengthAtLeast ρ (G (Quotient.mk _ β)) :=
      D.ae_transversePullback_length (h := Homeomorph.refl _) isKQuasiconformal_refl r (hrcal β D hD)
    have h₂ : D.AEParallelLengthAtLeast B (G (Quotient.mk _ β)) :=
      D.ae_transversePullback_length hh q (hqcal β D hD)
    exact h₁.midpoint D hρ hB hρexact hP h₂
  have hρf := transversePullbackDensity_ne_top r id
  have hBf := transversePullbackDensity_ne_top q h
  obtain ⟨hρi, hρint⟩ := integral_sq_chartPartitionMeasure_eq_densityArea hρ hρf hρfin hP
  obtain ⟨hBi, -⟩ := integral_sq_chartPartitionMeasure_eq_densityArea hB hBf hBfin hP
  have hmid := integral_sq_sub_le_of_densityArea_midpoint hρ hB hρf hBf hρfin hBfin hmin hP
  obtain ⟨hgm, hgi, hgint, hle⟩ := transportedQuadraticArea_chartPartition hq hqf hh hP hQ hdom
  let g (p : ℕ × ℂ) := (transportedQuadraticArea q h (x p.1) (h (x p.1)) p.2).toReal
  have hm (d : _ → ℂ → ℝ≥0∞) (hd : IsDensityFamily d) :
      Measurable (fun p : ℕ × ℂ => (d (x p.1) p.2).toReal) :=
    ENNReal.measurable_toReal.comp (measurable_from_prod_countable_right fun i => hd.1 (x i))
  have hs : 0 < Real.exp (2 * s) := Real.exp_pos _
  have he : Real.exp (2 * s) * Real.exp (2 * (t - s)) = Real.exp (2 * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hdom' : ∀ᵐ p ∂μ, Real.exp (2 * s) * (B (x p.1) p.2).toReal ^ 2 ≤ Real.exp (2 * t) * g p := by
    filter_upwards [hle] with p hp
    rw [← he, mul_assoc]
    exact mul_le_mul_of_nonneg_left hp hs.le
  have hEt : (∫ p, Real.exp (2 * t) * g p ∂μ) = Et := by
    rw [integral_const_mul, hgint]
  have hEs : Real.exp (2 * s) * (∫ p, (ρ (x p.1) p.2).toReal ^ 2 ∂μ) = Es := by
    rw [hρint, hρarea]
  exact integral_abs_sub_le_variation (hm B hB) (hm ρ hρ) (measurable_const.mul hgm)
    (hgi.const_mul _) hBi hρi hs hdom' hEt hEs (mul_nonneg hs.le ENNReal.toReal_nonneg) hmid hE

end Thurston
