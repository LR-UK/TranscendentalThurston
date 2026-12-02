module

public import Thurston.Obstruction.MarkedRationalWithClassicalInputs
public import Thurston.Levy.CylinderFreeCalibratedRationalRayCycle
public import Thurston.Obstruction.RationalCapDepth

@[expose] public section

/-! # The finite-degree marked sphere criterion -/

open Set Function Filter Topology SurfaceDynamics LiZhongQC TauCeti TauCeti.RiemannSurface MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal Classical Matrix
noncomputable section
namespace Thurston.TeichM

open LZBridge

/-- A total marked branched cover of the sphere outside signature
`(2,2,2,2)` is realised by a rational function exactly when it has no
Thurston obstruction. The classical inputs are those of the common
marked surface geometry. -/
theorem exists_marked_rational_iff_no_thurstonObstruction_of_classical_surface_geometry
    {S : Type} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
    [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    {A : Finset S} {f : LocalMap S}
    (hg : HasGenus S 0) (hex : ¬ IsExceptionalType 0 A.card 0)
    (h : PullbackHyp (A : Set S) f) (hFull : (f.source : Set S) = univ)
    (hValues : ∃ x y, f.totalize x ≠ f.totalize y) (hni : ¬ Injective f.totalize)
    (e : S → ℕ) (hLocal : ∀ x, IsLocalPowerAt f.totalize x (e x))
    (hBranch : ∀ x, 1 < e x → f.totalize x ∈ A)
    (hOrb : ¬ HasOrbifoldSignature2222 f.totalize e)
    (geom : MarkedThurstonGeometry hg hex) :
    (∃ F : RatFunc ℂ, IsMarkedRationalRealisation f (A : Set S) F) ↔
      ¬ HasThurstonObstruction h.forward := by
  by_cases hThree' : A.card = 3
  · rw [exists_marked_rational_realisation_iff hg hFull hValues]
    exact nonempty_holomorphicRealisation_iff_no_thurstonObstruction_of_three_marks hg hThree' h
  have hThree : ¬ (0 = 0 ∧ A.card = 3) := fun h' => hThree' h'.2
  have hTotal : Continuous f.totalize := by
    rw [← continuousOn_univ, ← hFull]
    exact f.continuousOn_totalize h.continuous
  have hForward : MapsTo f.totalize (A : Set S) (A : Set S) := by
    intro x hx
    have hf : x ∈ (f.source : Set S) := hFull.symm ▸ mem_univ x
    rw [f.totalize_eq hf]
    exact h.forward ⟨x, hf⟩ hx
  obtain ⟨d, m, hd, hm, hCount, hCov, hFour⟩ :=
    exists_rational_cap_depth_of_total_sphere hg hex h hFull hValues hni e hLocal hBranch hOrb
  have hFin (y : S) : (f.totalize ⁻¹' {y}).Finite := by simpa using (hCount 1 y).1
  refine exists_marked_rational_iff_no_thurstonObstruction_of_surface_geometry_and_cylinderFree
    hg hex h hFull hValues hni e hLocal hBranch hOrb geom ?_
  intro q G hq hunit F hNo _ M C hC hCfin hNorm hDist hPositive hRay
  let m₀ := MarkedStructure.base S
  choose r hT using fun t : ℝ≥0 => hRay t t.2
  let : MeasurableSpace (puncturedOpens (m₀.markImage A)) := borel _
  let : BorelSpace (puncturedOpens (m₀.markImage A)) := ⟨rfl⟩
  let (t : ℝ≥0) : MeasurableSpace (puncturedOpens ((M t).markImage A)) := borel _
  let (t : ℝ≥0) : BorelSpace (puncturedOpens ((M t).markImage A)) := ⟨rfl⟩
  let : SecondCountableTopology (puncturedOpens (m₀.markImage A)) :=
    (m₀.puncturedMarking A).symm.secondCountableTopology
  let (t : ℝ≥0) : SecondCountableTopology (puncturedOpens ((M t).markImage A)) :=
    ((M t).puncturedMarking A).symm.secondCountableTopology
  obtain ⟨π₀, hπ₀⟩ := exists_isHoloDiscCover_marked m₀ hg hex
  let p₀ : puncturedOpens (m₀.markImage A) :=
    ⟨π₀ 0, (LZBridge.mem_puncturedOpens_iff _ _).2 (hπ₀.not_mem 0 (by simp))⟩
  let : Nonempty (puncturedOpens (m₀.markImage A)) := ⟨p₀⟩
  let (t : ℝ≥0) : Nonempty (puncturedOpens ((M t).markImage A)) :=
    ⟨((m₀.puncturedMarking A).symm.trans ((M t).puncturedMarking A)) p₀⟩
  let Q (t : ℝ≥0) := (Real.exp (-(2 * (t : ℝ))) : ℂ) • r t
  have hHol (t : ℝ≥0) : IsHolQuadDiff (Q t) :=
    (holQuadDiffSubmodule _).smul_mem _ (hT t).terminal
  have hQfin := hunit.trans_ne ENNReal.one_ne_top
  have hFinQ (t : ℝ≥0) : quadDiffNorm (Q t) ≠ ⊤ :=
    (quadDiffNorm_normalised_teichmuller (hT t) (stretch_teichRayParameter t.2)).trans_ne hQfin
  apply hasThurstonObstruction_of_marked_levyCycle hg hex h geom.packing_bound
  apply hasLevyCycle_of_cylinderFree_calibrated_marked_rational_ray hg hex hThree h m hTotal hForward
    e hLocal hCov hFin hFour m₀ M hNo hunit r hT hDist G F.horizontal hCfin hNorm hPositive
    F.horizontal_finite F.vertical_calibration geom.packing_bound
  · intro t v hv
    have hRot : IsHolQuadDiff (v • Q t) := (holQuadDiffSubmodule _).smul_mem _ (hHol t)
    refine (MarkedFlatGeometry.of_compact A).disc_angle_of_bordered_index hg (M t) (v • Q t) hRot ?_
    rw [← quadAreaMeasure_univ hRot, quadAreaMeasure_smul (hHol t) v,
      hv, ENNReal.ofReal_one, one_smul, quadAreaMeasure_univ (hHol t)]
    exact hFinQ t
  · exact fun t => has_marked_conformalBandsBetweenFlatCores_of_borderedIndex (A := A)
      hg hex hThree (M t) ((MarkedFlatGeometry.of_compact A).bordered_index (M t)) (Q t) (hHol t) (hFinQ t)
  · exact fun t => F.flat_length (M t) t (r t) (hT t)
  · exact (MarkedFlatGeometry.of_compact A).bordered_index
  · exact geom.stable_degeneration m₀ M

local instance : ChartedSpace ℂ (OnePoint ℂ) := OnePoint.instChartedSpace

/-- Existence and Möbius uniqueness for the marked rational Thurston theorem. -/
theorem marked_rational_thurston_of_classical_surface_geometry
    {S : Type} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
    [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    {A : Finset S} {f : LocalMap S}
    (hg : HasGenus S 0) (hex : ¬ IsExceptionalType 0 A.card 0)
    (h : PullbackHyp (A : Set S) f) (hFull : (f.source : Set S) = univ)
    (hValues : ∃ x y, f.totalize x ≠ f.totalize y) (hni : ¬ Injective f.totalize)
    (e : S → ℕ) (hLocal : ∀ x, IsLocalPowerAt f.totalize x (e x))
    (hBranch : ∀ x, 1 < e x → f.totalize x ∈ A)
    (hOrb : ¬ HasOrbifoldSignature2222 f.totalize e)
    (geom : MarkedThurstonGeometry hg hex) :
    ((∃ F : RatFunc ℂ, IsMarkedRationalRealisation f (A : Set S) F) ↔
      ¬ HasThurstonObstruction h.forward) ∧
    ∀ F₁ F₂ : RatFunc ℂ, IsMarkedRationalRealisation f (A : Set S) F₁ →
      IsMarkedRationalRealisation f (A : Set S) F₂ →
      ∃ B : GL (Fin 2) ℂ, ∀ z : OnePoint ℂ,
        MeromorphicFunction.ratFuncEquiv F₂ (B • z) = B • MeromorphicFunction.ratFuncEquiv F₁ z := by
  exact ⟨exists_marked_rational_iff_no_thurstonObstruction_of_classical_surface_geometry
    hg hex h hFull hValues hni e hLocal hBranch hOrb geom,
    fun _ _ => exists_moebius_conjugacy_of_marked_rational_realisations
      hg hex h hFull hValues hni e hLocal hBranch hOrb⟩

end Thurston.TeichM
