module

public import Thurston.Obstruction.MarkedRationalRayCriterion
public import Thurston.Obstruction.MarkedThurstonWithClassicalInputs

@[expose] public section

/-! # The finite-degree marked sphere criterion -/

open Set Function Filter Topology SurfaceDynamics LiZhongQC TauCeti TauCeti.RiemannSurface
open scoped Manifold ContDiff ENNReal NNReal Classical
noncomputable section
namespace Thurston.TeichM

open LZBridge

/-- The finite-degree sphere criterion with the classical marked-surface
inputs and a separately specified cylinder-free construction. The
cylinder branch uses the same proof as the transcendental theorem. -/
theorem exists_marked_rational_iff_no_thurstonObstruction_of_surface_geometry_and_cylinderFree
    {S : Type} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
    [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    {A : Finset S} {f : LocalMap S}
    (hg : HasGenus S 0) (hex : ¬ IsExceptionalType 0 A.card 0)
    (h : PullbackHyp (A : Set S) f) (hFull : (f.source : Set S) = univ)
    (hValues : ∃ x y, f.totalize x ≠ f.totalize y) (hni : ¬ Injective f.totalize)
    (e : S → ℕ) (hLocal : ∀ x, IsLocalPowerAt f.totalize x (e x))
    (hBranch : ∀ x, 1 < e x → f.totalize x ∈ A)
    (hOrb : ¬ HasOrbifoldSignature2222 f.totalize e)
    (geom : MarkedThurstonGeometry hg hex)
    (hFree : ∀ {q G}, IsHolQuadDiff q → quadDiffNorm q = 1 →
      MarkedDirectionFoliations (MarkedStructure.base S) q G →
      CylinderFreeObstructionGeometry h q G) :
    (∃ F : RatFunc ℂ, IsMarkedRationalRealisation f (A : Set S) F) ↔
      ¬ HasThurstonObstruction h.forward := by
  by_cases hThree' : A.card = 3
  · rw [exists_marked_rational_realisation_iff hg hFull hValues]
    exact nonempty_holomorphicRealisation_iff_no_thurstonObstruction_of_three_marks hg hThree' h
  · have hThree : ¬ (0 = 0 ∧ A.card = 3) := fun h' => hThree' h'.2
    refine exists_marked_rational_iff_no_thurstonObstruction_of_escape hg hex h hFull hValues hni
      e hLocal hBranch hOrb (hasLargeMarkedAnnuli_of_nonexceptional (A := A) hg hex) ?_
    refine hasThurstonObstruction_of_unbounded_orbit_and_ray_obstructions hg hex h hThree
      geom.packing_bound geom.modulus_duality ?_
    intro iso o ho
    obtain ⟨M, hM⟩ := geom.measured_foliations hThree iso o ho
    refine ⟨M, fun v hv => ?_⟩
    let q := baseMarkedQuadraticDifferential (iso.symm v).1
    let G := (M.vertical v).1
    have hData {P : Finset S} (hP : P = A) :
        let q₀ : puncturedOpens P → ℂ → ℂ :=
          cast (congrArg (fun P : Finset S => puncturedOpens P → ℂ → ℂ) hP.symm) (iso.symm v).1
        IsHolQuadDiff q₀ ∧ quadDiffNorm q₀ = 1 := by
      subst P
      exact ⟨(admissibleQDInterior_holomorphic (baseStructure S A hg)).1 _ (iso.symm v).2, hv⟩
    obtain ⟨hq, hunit⟩ : IsHolQuadDiff q ∧ quadDiffNorm q = 1 := hData (base_markImage_eq A)
    obtain ⟨F⟩ := hM v hv
    have hfin : quadDiffNorm q ≠ ⊤ := hunit.trans_ne ENNReal.one_ne_top
    refine ⟨?_, hFree hq hunit F⟩
    exact verticalCylinderGeometry_of_foliation_bound hg hex hThree hq hfin F.vertical_cylinder
      ((MarkedFlatGeometry.of_compact A).disc_angle_of_bordered_index hg (MarkedStructure.base S) q hq hfin)
      (has_marked_conformalBandsBetweenFlatCores_of_borderedIndex (A := A) hg hex hThree
        (MarkedStructure.base S) ((MarkedFlatGeometry.of_compact A).bordered_index _) q hq hfin)

end Thurston.TeichM
