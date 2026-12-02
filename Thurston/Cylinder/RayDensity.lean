module

public import Thurston.Cylinder.AuxDensity
public import Thurston.Cylinder.CylinderDensityY
public import Thurston.Cylinder.FlowLift

@[expose] public section

/-! # The reference density with lifted cylinders and flow windows -/

open Set MeasureTheory LiZhongQC
open scoped ENNReal ContDiff Manifold

noncomputable section

namespace Thurston

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- The transversal and window data needed to charge long trajectories with a flow weight. -/
def HasLiftFlowWindows (q : X → ℂ → ℂ) (G : Y → X) (V : TopologicalSpace.Opens Y)
    (ψ : PartitionOfUnity Y Y) (w : Y → ℝ≥0∞) : Prop :=
  ∃ (F : ℕ → ℂ → V) (r : ℕ → ℝ) (W : ℕ → ℕ → Set Y) (c : ℕ → ℝ≥0∞),
    (∀ n, 0 < r n ∧ ∀ u ∈ rect (-r n) (r n) (-r n) (r n),
      s26v_a_IsNatAt (liftQDHol q (fun p : V => G p)) (F n) u) ∧
    (∀ p : V, liftQDHol q (fun p : V => G p) p (chartAt ℂ p p) ≠ 0 →
      ∃ n, p ∈ F n '' rect (-r n) (r n) (-r n) (r n)) ∧
    (∀ n, c n ≠ 0 ∧ c n ≤ 1) ∧
    (∀ n j, ∀ p ∈ W n j,
      c n * ENNReal.ofReal (((2 : ℝ) ^ j)⁻¹ * qRatio ψ (liftQD q G) p) ≤ w p) ∧
    (∀ n j, ∀ y : ℝ, |y| < r n →
      F n (y * Complex.I) ∉ s26v_E (liftQDHol q (fun p : V => G p)) →
      ∀ γ : C(ℝ, V), s26v_IsTraj (liftQDHol q (fun p : V => G p)) γ →
      γ 0 = F n (y * Complex.I) →
      ∀ t ∈ Ioo (-(2 : ℝ) ^ (j + 1)) ((2 : ℝ) ^ (j + 1)), (γ t : Y) ∈ W n j)

/-- The exact base density for a countable family of lifted cylinders on an open regular
locus. Its weight also retains the flow windows and the exterior and critical-set penalties.
The flow differential can be `-q` when the cylinders are vertical for `q`. -/
theorem exists_base_density_lift [T2Space Y] [SecondCountableTopology Y] [CompactSpace Y]
    [TopologicalSpace.PseudoMetrizableSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {ψ : PartitionOfUnity Y Y} (hψ : ψ.IsSubordinate fun i => (chartAt ℂ i).source)
    {x : ℕ → Y} {P : ℕ → Set Y} (hP : IsChartPartition Y x P)
    {q qv : X → ℂ → ℂ} (hq : IsHolQuadDiff q) (hqv : IsHolQuadDiff qv) {G : Y → X} {V : TopologicalSpace.Opens Y}
    (hG : ∀ p ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G p)
    (hq0 : (V : Set Y).Nonempty →
      ∃ p : V, liftQDHol qv (fun p : V => G p) p (chartAt ℂ p p) ≠ 0)
    {E : Set Y} (hE : IsAreaNull E) {N : ℝ≥0∞} (hN : N ≠ 0) (hNt : N ≠ ⊤)
    {ι : Type*} [Countable ι] {D : ι → FlatCylChart (liftQD q G)}
    (hDV : ∀ j, (D j).F '' flatStrip (D j).w ⊆ V) {b : ℝ} (hb : 0 ≤ b)
    (hmod : (∑' j, ENNReal.ofReal ((D j).w / (D j).ℓ)) ≤ ENNReal.ofReal b)
    {a : ℝ} (ha : 0 < a) :
    ∃ (ε : ℝ) (O : Set Y) (ρ : Y → ℂ → ℝ≥0∞) (w : Y → ℝ≥0∞) (C : ℝ),
      0 < ε ∧ IsOpen O ∧ (V : Set Y)ᶜ ⊆ O ∧ IsDensityFamily ρ ∧ IsExactDensityFamily ρ ∧
      (∀ y z, cylDensity D y z ≤ ρ y z) ∧ LowerSemicontinuous w ∧
      (∀ y z, z ∈ (chartAt ℂ y).target →
        w ((chartAt ℂ y).symm z) * bgDensity ψ y z ≤ ρ y z) ∧
      (∀ p, ENNReal.ofReal ε ≤ w p) ∧ (∀ p ∈ O, N ≤ w p) ∧ (∀ p ∈ E, w p = ⊤) ∧
      ((V : Set Y).Nonempty → HasLiftFlowWindows qv G V ψ w) ∧
      chartDensityMeasure ρ x P V ≤ ENNReal.ofReal ((Real.sqrt b + a) ^ 2) ∧
      0 ≤ C ∧ chartDensityMeasure ρ x P (V : Set Y)ᶜ ≤ ENNReal.ofReal C := by
  have hDG (j : ι) (p : Y) (hp : p ∈ (D j).F '' flatStrip (D j).w) :
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G p := hG p (hDV j hp)
  have hA : densityArea (cylDensity D) ≤ ENNReal.ofReal b :=
    (densityArea_cylDensity_le_tsum hq D hDG hP).trans hmod
  have hflow (η : ℝ≥0∞) (hη : η ≠ 0) :
      ∃ (ρf : Y → ℂ → ℝ≥0∞) (wf : Y → ℝ≥0∞),
        IsDensityFamily ρf ∧ IsExactDensityFamily ρf ∧ densityArea ρf ≤ η ∧
        LowerSemicontinuous wf ∧
        (∀ y z, z ∈ (chartAt ℂ y).target →
          wf ((chartAt ℂ y).symm z) * bgDensity ψ y z ≤ ρf y z) ∧
        ((V : Set Y).Nonempty → HasLiftFlowWindows qv G V ψ wf) := by
    by_cases hV : (V : Set Y).Nonempty
    · obtain ⟨F, r, W, c, ρf, wf, hnat, hcov, hW, hρf, hρfa, hwf, hwfd, hc, hwW, hwin, hρeq⟩ :=
        exists_flowDensity_lift hψ hqv hG (hq0 hV) hP hη
      have hρe : IsExactDensityFamily ρf := by
        rw [hρeq]
        exact isExactDensityFamily_flow_liftQD (fun n j p hp => hG p ((hW n j).2 hp)) c
      exact ⟨ρf, wf, hρf, hρe, hρfa, hwf, hwfd, fun _ => ⟨F, r, W, c, hnat, hcov, hc, hwW, hwin⟩⟩
    · have hρ0 : IsDensityFamily (fun (_ : Y) (_ : ℂ) => (0 : ℝ≥0∞)) := isDensityFamily_zero
      have harea : densityArea (fun (_ : Y) (_ : ℂ) => (0 : ℝ≥0∞)) = 0 := by
        rw [densityArea_eq_tsum hρ0 hP]
        simp
      exact ⟨fun _ _ => 0, fun _ => 0, hρ0, fun _ _ _ _ _ => by simp, by rw [harea]; exact zero_le,
        lowerSemicontinuous_const, fun _ _ _ => by simp, fun h => (hV h).elim⟩
  obtain ⟨ε, O, ρ, w, C, hε, hO, hVO, hρ, hρe, hDc, hw, hwd, hwε, hwO, hwE,
    ⟨wf, hW, hwf⟩, hVa, hC, hEa⟩ :=
    exists_base_density_regions hψ hP hE V.isOpen hN hNt hb ha (isDensityFamily_cylDensity hq D hDG)
      (isExactDensityFamily_cylDensity D hDG) hA hflow
  refine ⟨ε, O, ρ, w, C, hε, hO, hVO, hρ, hρe, hDc, hw, hwd, hwε, hwO, hwE, ?_, hVa, hC, hEa⟩
  intro hV
  obtain ⟨F, r, W, c, hnat, hcov, hc, hwW, hwin⟩ := hW hV
  exact ⟨F, r, W, c, hnat, hcov, hc, fun n j p hp => (hwW n j p hp).trans (hwf p), hwin⟩

end Thurston
