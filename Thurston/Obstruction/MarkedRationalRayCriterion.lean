module

public import Thurston.Obstruction.ConditionalMarkedThurston
public import Thurston.Obstruction.MarkedRationalCriterion

@[expose] public section

/-! # The rational criterion from the actual marked ray -/

open Set Function Filter Topology SurfaceDynamics LiZhongQC
open scoped Manifold ContDiff ENNReal NNReal
noncomputable section
namespace Thurston.TeichM

open LZBridge
variable {S : Type} [TopologicalSpace S] [T2Space S] [ConnectedSpace S]
  [CompactSpace S] [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  {A : Finset S} {f : LocalMap S}

omit [SecondCountableTopology S] in
/-- A rational pullback's unbounded orbit gives the common ray.
Its cylinder branch gives an obstruction directly and its cylinder-free
branch uses the supplied proof of obstruction along that ray. -/
theorem hasThurstonObstruction_of_unbounded_orbit_and_ray_obstructions
    {g : ℕ} (hg : HasGenus S g) (hex : ¬ IsExceptionalType g A.card 0)
    (h : PullbackHyp (A : Set S) f) (hThree : ¬ (g = 0 ∧ A.card = 3))
    (hPack : CurveClassPackingBound A (3 * g + A.card - 3))
    (hDual : ∀ (m : MarkedStructure S) (γ : SimpleClass A),
      normSq m (weightedCurve A 1 γ) * γ.mod m = 1)
    (hMF : ∀ (e : admissibleQDInterior (baseStructure S A hg) ≃ₗ[ℝ]
        EuclideanSpace ℝ (Fin (Module.finrank ℝ (admissibleQDInterior (baseStructure S A hg)))))
        (o : TeichM S A hg hex), toLZTeich hg o = finiteTypeBaseClass hg A →
      ∃ M : MeasuredFoliationGeometry hg hex e o,
        ∀ v, quadDiffNorm (e.symm v).1 = 1 →
          let q := baseMarkedQuadraticDifferential (e.symm v).1
          let G := (M.vertical v).1
          VerticalCylinderGeometry q G ∧ CylinderFreeObstructionGeometry h q G)
    (hUnbounded : ¬ Bornology.IsBounded (range fun n : ℕ =>
      (pullbackM hg hex h)^[n] (Teich.base S (A : Set S) : TeichM S A hg hex))) :
    HasThurstonObstruction h.forward := by
  have hσ : LipschitzWith 1 (pullbackM hg hex h) := LipschitzWith.of_dist_le_mul fun x y => by
    rw [NNReal.coe_one, one_mul]
    change Teich.dist (A : Set S) (Teich.pullback h x) (Teich.pullback h y) ≤ Teich.dist (A : Set S) x y
    exact Teich.dist_pullback_le h x y
  obtain ⟨m, q, G, C, ⟨hCyl, hCap⟩, hunit, hq, hqne, hnull, hC, hCfin, hbound, hDist, hPositive, hRay⟩ :=
    exists_actual_marked_obstruction_ray_of_unbounded_orbit hg hex hThree
      (fun q G => VerticalCylinderGeometry q G ∧ CylinderFreeObstructionGeometry h q G)
      hMF h hσ hUnbounded
  rcases isEmpty_or_nonempty (FlatCylChart q) with hFree | hCylinder
  · exact hCap hFree hunit m C hC hCfin hbound hDist hPositive hRay
  · obtain ⟨ι, D, j, hDistinct, hWeighted⟩ := hCyl hCylinder
    let X := puncturedOpens (MarkedStructure.markImage (MarkedStructure.base S) A)
    have hRay' (t : ℝ) (ht : 0 ≤ t) :
        ∃ (U : TopologicalSpace.Opens (m t).carrier) (T : X ≃ₜ U) (r : U → ℂ → ℂ) (k : ℝ),
          (∀ s : X, (T s : (m t).carrier) = ((MarkedStructure.base S).marking.symm.trans (m t).marking) s) ∧
          IsTeichmullerMap T q r k ∧ (1 + k) / (1 - k) = Real.exp (2 * t) := by
      obtain ⟨r, hr⟩ := hRay t ht
      exact ⟨puncturedOpens ((m t).markImage A),
        ((MarkedStructure.base S).puncturedMarking A).symm.trans ((m t).puncturedMarking A), r,
        teichRayParameter t, fun _ => rfl, hr, stretch_teichRayParameter ht⟩
    have hfin : quadDiffNorm q ≠ ⊤ := by simp [hunit]
    let w (j : ι) : ℝ≥0 := (D.chart j).w.toNNReal
    have hw (j : ι) : 0 < w j := Real.toNNReal_pos.2 (D.chart j).hw
    have hwCast (j : ι) : (w j : ℝ≥0∞) = ENNReal.ofReal (D.chart j).w := by
      rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (D.chart j).hw.le]
    exact hasThurstonObstruction_of_marked_cylinder_ray hg hex h (MarkedStructure.base S) m hq hqne hfin hnull hRay'
      D j hDistinct hPack w hw G
      (fun i β => (hwCast i).symm ▸ hWeighted i β) hC hCfin hDual hbound

/-- The actual ray turns orbit escape into a Thurston obstruction
using the established cylinder branch and the supplied placed cap
chain in the cylinder-free branch. The argument uses no assumption
on the number of sheets of the pullback map. -/
theorem hasThurstonObstruction_of_unbounded_orbit_and_cap_geometry
    {g : ℕ} (hg : HasGenus S g) (hex : ¬ IsExceptionalType g A.card 0)
    (h : PullbackHyp (A : Set S) f) (hThree : ¬ (g = 0 ∧ A.card = 3))
    (hPack : CurveClassPackingBound A (3 * g + A.card - 3))
    (hDual : ∀ (m : MarkedStructure S) (γ : SimpleClass A),
      normSq m (weightedCurve A 1 γ) * γ.mod m = 1)
    (hMF : ∀ (e : admissibleQDInterior (baseStructure S A hg) ≃ₗ[ℝ]
        EuclideanSpace ℝ (Fin (Module.finrank ℝ (admissibleQDInterior (baseStructure S A hg)))))
        (o : TeichM S A hg hex), toLZTeich hg o = finiteTypeBaseClass hg A →
      ∃ M : MeasuredFoliationGeometry hg hex e o,
        ∀ v, quadDiffNorm (e.symm v).1 = 1 →
          let q := baseMarkedQuadraticDifferential (e.symm v).1
          let G := (M.vertical v).1
          VerticalCylinderGeometry q G ∧ CylinderFreeCapGeometry h q G)
    (hUnbounded : ¬ Bornology.IsBounded (range fun n : ℕ =>
      (pullbackM hg hex h)^[n] (Teich.base S (A : Set S) : TeichM S A hg hex))) :
    HasThurstonObstruction h.forward := by
  apply hasThurstonObstruction_of_unbounded_orbit_and_ray_obstructions hg hex h hThree hPack hDual ?_ hUnbounded
  intro e o ho
  obtain ⟨M, hM⟩ := hMF e o ho
  refine ⟨M, fun v hv => ?_⟩
  obtain ⟨hCylinder, hCaps⟩ := hM v hv
  refine ⟨hCylinder, ?_⟩
  intro hFree hunit m C hC hCfin hBound hDist hPositive hRay
  obtain ⟨chain⟩ := hCaps hFree hunit m C hC hCfin hBound hDist hPositive hRay
  exact chain.hasThurstonObstruction hg hex h

/-- For a marked total sphere map of degree at least two outside
signature `(2,2,2,2)`, the actual marked ray gives the rational
criterion under the geometric inputs for its two branches. -/
theorem exists_marked_rational_iff_no_thurstonObstruction_of_ray_geometry
    (hg : HasGenus S 0) (hex : ¬ IsExceptionalType 0 A.card 0)
    (h : PullbackHyp (A : Set S) f) (hFull : (f.source : Set S) = univ)
    (hValues : ∃ x y, f.totalize x ≠ f.totalize y) (hni : ¬ Injective f.totalize)
    (e : S → ℕ) (hlocal : ∀ x, TauCeti.IsLocalPowerAt f.totalize x (e x))
    (hbranch : ∀ x, 1 < e x → f.totalize x ∈ A)
    (horb : ¬ HasOrbifoldSignature2222 f.totalize e) (hAnnuli : HasLargeMarkedAnnuli A)
    (hPack : CurveClassPackingBound A (A.card - 3))
    (hDual : ∀ (m : MarkedStructure S) (γ : SimpleClass A),
      normSq m (weightedCurve A 1 γ) * γ.mod m = 1)
    (hMF : A.card ≠ 3 →
      ∀ (e : admissibleQDInterior (baseStructure S A hg) ≃ₗ[ℝ]
        EuclideanSpace ℝ (Fin (Module.finrank ℝ (admissibleQDInterior (baseStructure S A hg)))))
        (o : TeichM S A hg hex), toLZTeich hg o = finiteTypeBaseClass hg A →
      ∃ M : MeasuredFoliationGeometry hg hex e o,
        ∀ v, quadDiffNorm (e.symm v).1 = 1 →
          let q := baseMarkedQuadraticDifferential (e.symm v).1
          let G := (M.vertical v).1
          VerticalCylinderGeometry q G ∧ CylinderFreeCapGeometry h q G) :
    (∃ F : RatFunc ℂ, IsMarkedRationalRealisation f (A : Set S) F) ↔
      ¬ HasThurstonObstruction h.forward := by
  by_cases hThree : A.card = 3
  · rw [exists_marked_rational_realisation_iff hg hFull hValues]
    exact nonempty_holomorphicRealisation_iff_no_thurstonObstruction_of_three_marks hg hThree h
  exact exists_marked_rational_iff_no_thurstonObstruction_of_escape hg hex h hFull hValues hni e hlocal
    hbranch horb hAnnuli (hasThurstonObstruction_of_unbounded_orbit_and_cap_geometry hg hex h
      (fun ⟨_, h⟩ => hThree h) (by simpa using hPack) hDual (hMF hThree))

end Thurston.TeichM
