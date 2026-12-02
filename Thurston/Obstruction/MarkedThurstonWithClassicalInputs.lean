module

public import Thurston.Obstruction.VerticalCylinderFromFoliation
public import Thurston.Obstruction.MarkedLevyCycleToOrdinary
public import Thurston.Levy.MarkedFlatDiscAngleFromIndex
public import Thurston.Topology.GenusZeroPacking
public import Thurston.Levy.CylinderFreeCalibratedRayCycle

@[expose] public section

/-! # Marked transcendental Thurston existence and uniqueness -/

open Set Function Filter Topology SurfaceDynamics LiZhongQC MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal Classical
noncomputable section
namespace Thurston.TeichM

open LZBridge
universe u
variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S]
  [CompactSpace S] [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  {A : Finset S} {g : ℕ} {f : LocalMap S}

/-- Classical comparisons and geometry on the finite-type marked surfaces. -/
structure MarkedThurstonGeometry (hg : HasGenus S g) (hex : ¬ IsExceptionalType g A.card 0) : Prop where
  packing_nonzero_genus : g ≠ 0 → CurveClassPackingBound A (3 * g + A.card - 3)
  modulus_duality : ∀ (m : MarkedStructure S) (γ : SimpleClass A),
    normSq m (weightedCurve A 1 γ) * γ.mod m = 1
  stable_degeneration : HasMarkedStableDegeneration A
  measured_foliations : ¬ (g = 0 ∧ A.card = 3) →
    ∀ (e : admissibleQDInterior (baseStructure S A hg) ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin (Module.finrank ℝ (admissibleQDInterior (baseStructure S A hg)))))
      (o : TeichM S A hg hex), toLZTeich hg o = finiteTypeBaseClass hg A →
      ∃ M : MeasuredFoliationGeometry hg hex e o,
        ∀ v, quadDiffNorm (e.symm v).1 = 1 →
          Nonempty (MarkedDirectionFoliations (MarkedStructure.base S)
            (baseMarkedQuadraticDifferential (e.symm v).1) (M.vertical v).1)

/-- On a sphere the packing bound follows from disjoint geodesic
representatives and the sharp sphere count. -/
theorem MarkedThurstonGeometry.packing_bound {hg : HasGenus S g}
    {hex : ¬ IsExceptionalType g A.card 0} (G : MarkedThurstonGeometry hg hex) :
    CurveClassPackingBound A (3 * g + A.card - 3) := by
  by_cases h : g = 0
  · subst g
    simpa only [mul_zero, zero_add] using curveClassPackingBound_of_genus_zero hg hex
  · exact G.packing_nonzero_genus h

/-- The marked transcendental Thurston theorem using classical geometry of
marked surfaces, measured foliations, and quadratic differentials. -/
theorem marked_transcendental_thurston_of_classical_surface_geometry
    (hg : HasGenus S g) (hex : ¬ IsExceptionalType g A.card 0)
    (h : PullbackHyp (A : Set S) f)
    (hdom : (f.source : Set S).Nonempty)
    (hIslands : ∀ x₀ ∈ (f.source : Set S), ∀ y ∉ (A : Set S),
      {x | x ∈ connectedComponentIn (f.source : Set S) x₀ ∧ f.totalize x = y}.Infinite)
    (classicalGeometry : MarkedThurstonGeometry hg hex) :
    (Nonempty (HolomorphicRealisation f (A : Set S)) ↔ ¬ HasThurstonObstruction h.forward) ∧
      ∀ R₁ R₂ : HolomorphicRealisation f (A : Set S),
        ∃! c : R₁.carrier ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ R₂.carrier,
          IsotopicToIdRel (A : Set S) ((R₁.markTarget.trans c.toHomeomorph).trans R₂.markTarget.symm) ∧
          (∀ u, R₂.markSource.symm (c u) ∈ (f.source : Set S) ↔
            R₁.markSource.symm u ∈ (f.source : Set S)) ∧
          ∀ u, R₁.markSource.symm u ∈ (f.source : Set S) →
            R₂.markTarget (f.totalize (R₂.markSource.symm (c u))) =
              c (R₁.markTarget (f.totalize (R₁.markSource.symm u))) := by
  have hPack := classicalGeometry.packing_bound
  have hAnnuli : HasLargeMarkedAnnuli A := hasLargeMarkedAnnuli_of_nonexceptional (A := A) hg hex
  obtain ⟨_, hDual, hStable, hMF⟩ := classicalGeometry
  let hFlat := MarkedFlatGeometry.of_compact A
  refine marked_transcendental_thurston_of_ray_obstructions hg hex h hdom hIslands hAnnuli hPack hDual ?_
  intro hthree e o ho
  obtain ⟨M, hM⟩ := hMF hthree e o ho
  refine ⟨M, fun v hv => ?_⟩
  let m₀ := MarkedStructure.base S
  let q := baseMarkedQuadraticDifferential (e.symm v).1
  let G := (M.vertical v).1
  obtain ⟨F⟩ := hM v hv
  have hData {P : Finset S} (hP : P = A) :
      let q₀ : puncturedOpens P → ℂ → ℂ :=
        cast (congrArg (fun P : Finset S => puncturedOpens P → ℂ → ℂ) hP.symm) (e.symm v).1
      IsHolQuadDiff q₀ ∧ quadDiffNorm q₀ = 1 := by
    subst P
    exact ⟨(admissibleQDInterior_holomorphic (baseStructure S A hg)).1 _ (e.symm v).2, hv⟩
  obtain ⟨hq, hunit⟩ : IsHolQuadDiff q ∧ quadDiffNorm q = 1 := hData (base_markImage_eq A)
  have hqfin : quadDiffNorm q ≠ ⊤ := hunit.trans_ne ENNReal.one_ne_top
  change VerticalCylinderGeometry q G ∧ CylinderFreeObstructionGeometry h q G
  constructor
  · exact verticalCylinderGeometry_of_foliation_bound hg hex hthree hq hqfin F.vertical_cylinder
      (hFlat.disc_angle_of_bordered_index hg m₀ q hq hqfin) (has_marked_conformalBandsBetweenFlatCores_of_borderedIndex (A := A) hg hex hthree
        m₀ (hFlat.bordered_index m₀) q hq hqfin)
  · intro hFree _ m C _ hC hBound hDist hPositive hRay
    choose r hT using fun t : ℝ≥0 => hRay t t.2
    let : MeasurableSpace (puncturedOpens (m₀.markImage A)) := borel _
    let : BorelSpace (puncturedOpens (m₀.markImage A)) := ⟨rfl⟩
    let (t : ℝ≥0) : MeasurableSpace (puncturedOpens ((m t).markImage A)) := borel _
    let (t : ℝ≥0) : BorelSpace (puncturedOpens ((m t).markImage A)) := ⟨rfl⟩
    let : SecondCountableTopology (puncturedOpens (m₀.markImage A)) :=
      (m₀.puncturedMarking A).symm.secondCountableTopology
    let (t : ℝ≥0) : SecondCountableTopology (puncturedOpens ((m t).markImage A)) :=
      ((m t).puncturedMarking A).symm.secondCountableTopology
    obtain ⟨π₀, hπ₀⟩ := exists_isHoloDiscCover_marked m₀ hg hex
    let p₀ : puncturedOpens (m₀.markImage A) :=
      ⟨π₀ 0, (LZBridge.mem_puncturedOpens_iff _ _).2 (hπ₀.not_mem 0 (by simp))⟩
    let : Nonempty (puncturedOpens (m₀.markImage A)) := ⟨p₀⟩
    let (t : ℝ≥0) : Nonempty (puncturedOpens ((m t).markImage A)) :=
      ⟨((m₀.puncturedMarking A).symm.trans ((m t).puncturedMarking A)) p₀⟩
    let Q (t : ℝ≥0) := (Real.exp (-(2 * (t : ℝ))) : ℂ) • r t
    have hHol (t : ℝ≥0) : IsHolQuadDiff (Q t) :=
      (holQuadDiffSubmodule _).smul_mem _ (hT t).terminal
    have hFin (t : ℝ≥0) : quadDiffNorm (Q t) ≠ ⊤ :=
      (quadDiffNorm_normalised_teichmuller (hT t) (stretch_teichRayParameter t.2)).trans_ne hqfin
    apply hasThurstonObstruction_of_marked_levyCycle hg hex h hPack
    apply hasLevyCycle_of_cylinderFree_calibrated_marked_ray hg hex hthree h hIslands m₀ m
      hFree hunit r hT hDist G F.horizontal hC hBound hPositive F.horizontal_finite
      F.vertical_calibration hPack
    · intro t v hv
      have hRot : IsHolQuadDiff (v • Q t) := (holQuadDiffSubmodule _).smul_mem _ (hHol t)
      refine hFlat.disc_angle_of_bordered_index hg (m t) (v • Q t) hRot ?_
      rw [← quadAreaMeasure_univ hRot, quadAreaMeasure_smul (hHol t) v,
        hv, ENNReal.ofReal_one, one_smul, quadAreaMeasure_univ (hHol t)]
      exact hFin t
    · exact fun t => has_marked_conformalBandsBetweenFlatCores_of_borderedIndex (A := A)
        hg hex hthree (m t) (hFlat.bordered_index (m t)) (Q t) (hHol t) (hFin t)
    · exact fun t => F.flat_length (m t) t (r t) (hT t)
    · exact hFlat.bordered_index
    · exact hStable m₀ m

end Thurston.TeichM

