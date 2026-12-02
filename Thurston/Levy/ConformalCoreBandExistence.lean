module

public import Thurston.Levy.ConformalCoreClassUniqueness
public import Thurston.Levy.MiddleCoreBandCoordinates
public import Thurston.Levy.PeripheralCylinderGaussBonnet
public import Thurston.Levy.FlatDiscAngleFromBorderedIndex
public import Thurston.Analysis.QuadAreaScalar
public import Thurston.Topology.ConformalRadialBand

@[expose] public section

/-! # Parallel flat cores have a common annular coordinate -/

open Set Function Metric MeasureTheory LiZhongQC
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] {P : Finset X}

/-- The common conformal band follows from holomorphic annular
uniformisation, reflection at each analytic core, and the nonperipheral
character of regular flat cores. -/
theorem hasConformalBandsBetweenFlatCores_of_nonperipheral
    {π : ℂ → X} (hπ : MS.IsHoloDiscCover (P : Set X) π)
    {q : puncturedOpens P → ℂ → ℂ}
    (hq : IsHolQuadDiff q)
    (hNon : ∀ (c : ℂ) (D : FlatCylChart (c • q)), ¬ IsPeripheralLoop P D.annulus.core) :
    HasConformalBandsBetweenFlatCores q := by
  intro v w D E hDis hDE
  have hHol (c : ℂ) : IsHolQuadDiff (c • q) := (holQuadDiffSubmodule _).smul_mem c hq
  let A : Bool → ConfAnnulus (puncturedOpens P) := fun i => Bool.rec D.annulus E.annulus i
  have hA : ∀ i, (A i).HasCore E.annulus.core := by
    intro i
    cases i
    · exact hDE
    · exact Or.inl (ContinuousMap.Homotopic.refl _)
  have hED := D.isEssentialLoop_core_of_holoDiscCover hπ (hHol v)
  have hEE := E.isEssentialLoop_core_of_holoDiscCover hπ (hHol w)
  have hEss : ∀ i, IsEssentialLoop (A i).core := by
    intro i
    cases i
    · exact hED
    · exact hEE
  obtain ⟨r, hr₁, hr₂, hr⟩ := D.exists_middle_radial_core
  obtain ⟨s, hs₁, hs₂, hs⟩ := E.exists_middle_radial_core
  let ρ : Bool → ℝ := fun i => Bool.rec r s i
  have hρ : ∀ i, (A i).r₁ < ρ i ∧ ρ i < (A i).r₂ := by
    intro i
    cases i
    · exact ⟨hr₁, hr₂⟩
    · exact ⟨hs₁, hs₂⟩
  obtain ⟨p, hp, l, R, u, hl, hl₁, hR, hRu, F, hFd, hFi, hC⟩ :=
    exists_conformal_band_of_radial_cores hπ hEE (hNon w E) A hA hDis hEss ρ hρ
  have hC₀ (z : ℂ) (hz : z ∈ sphere 0 (if p false then (1 : ℝ) else R)) :
      ∃ t ∈ flatStrip D.w, t.im = D.w / 2 ∧ D.F t = F z := by
    have h := mem_image_of_mem F hz
    rw [hC false] at h
    obtain ⟨x, hx, he⟩ := h
    obtain ⟨t, ht, ht', ht''⟩ := hr x hx
    exact ⟨t, ht, ht', ht''.trans he⟩
  have hC₁ (z : ℂ) (hz : z ∈ sphere 0 (if p true then (1 : ℝ) else R)) :
      ∃ t ∈ flatStrip E.w, t.im = E.w / 2 ∧ E.F t = F z := by
    have h := mem_image_of_mem F hz
    rw [hC true] at h
    obtain ⟨x, hx, he⟩ := h
    obtain ⟨t, ht, ht', ht''⟩ := hs x hx
    exact ⟨t, ht, ht', ht''.trans he⟩
  cases h : p false
  · have h' : p true = true := by
      cases ht : p true
      · exact (Bool.false_ne_true (hp (h.trans ht.symm))).elim
      · rfl
    let B : ConformalBandBetweenFlatCores E D :=
      ⟨l, 1, R, u, hl, hl₁, hR, hRu, F, hFd, hFi,
        by simpa [h'] using hC₁,
        by simpa [h] using hC₀⟩
    exact ⟨B.symm⟩
  · have h' : p true = false := by
      cases ht : p true
      · rfl
      · exact (Bool.false_ne_true (hp (h.trans ht.symm))).elim
    exact ⟨⟨l, 1, R, u, hl, hl₁, hR, hRu, F, hFd, hFi,
        by simpa [h] using hC₀,
        by simpa [h'] using hC₁⟩⟩

/-- In the marked setting, the flat disc angle formula supplies the
nonperipheral character required for the conformal band. -/
theorem hasConformalBandsBetweenFlatCores_of_flatDiscAngleFormula
    {π : ℂ → X} (hπ : MS.IsHoloDiscCover (P : Set X) π)
    (hFill : ∀ a ∈ P,
      (∃ p : ℂ → X, MS.IsHoloDiscCover ((P : Set X) \ {a}) p) ∨
      ∃ p : ℂ → ↥(((P : Set X) \ {a})ᶜ), IsCoveringMap p ∧ Surjective p)
    {q : puncturedOpens P → ℂ → ℂ}
    (hq : IsHolQuadDiff q)
    (hAngle : ∀ c : ℂ, FlatDiscAngleFormula (c • q)) :
    HasConformalBandsBetweenFlatCores q :=
  hasConformalBandsBetweenFlatCores_of_nonperipheral hπ hq fun c D =>
    D.not_isPeripheralLoop_core_of_flatDiscAngleFormula hπ hFill
      ((holQuadDiffSubmodule _).smul_mem c hq) (hAngle c)

/-- A finite-area holomorphic quadratic differential requires only the
bordered index, together with the covers of the surface and its one-mark
fillings, for the flat-core annulus. -/
theorem hasConformalBandsBetweenFlatCores_of_borderedQuadraticIndex
    [ConnectedSpace X] [SecondCountableTopology X]
    {g : ℕ} (hX : HasGenus X g) (hIndex : HasBorderedQuadraticIndex X)
    {π : ℂ → X} (hπ : MS.IsHoloDiscCover (P : Set X) π)
    (hFill : ∀ a ∈ P,
      (∃ p : ℂ → X, MS.IsHoloDiscCover ((P : Set X) \ {a}) p) ∨
      ∃ p : ℂ → ↥(((P : Set X) \ {a})ᶜ), IsCoveringMap p ∧ Surjective p)
    {q : puncturedOpens P → ℂ → ℂ} (hq : IsHolQuadDiff q) (hfin : quadDiffNorm q ≠ ⊤) :
    HasConformalBandsBetweenFlatCores q := by
  let Y := puncturedOpens P
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  let : Nonempty Y := ⟨⟨π 0, hπ.not_mem 0 (by simp)⟩⟩
  have hHol (c : ℂ) : IsHolQuadDiff (c • q) := (holQuadDiffSubmodule _).smul_mem c hq
  have hFin (c : ℂ) : quadDiffNorm (c • q) ≠ ⊤ := by
    rw [← quadAreaMeasure_univ (hHol c), quadAreaMeasure_smul hq, smul_apply,
      smul_eq_mul, quadAreaMeasure_univ hq]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  intro v w D E hDis hDE
  exact hasConformalBandsBetweenFlatCores_of_flatDiscAngleFormula hπ hFill hq
    (fun c => flatDiscAngleFormula_of_borderedQuadraticIndex hX hIndex (hHol c) (hFin c)) D E hDis hDE

end Thurston
