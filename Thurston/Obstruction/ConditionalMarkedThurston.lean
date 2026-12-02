module

public import Thurston.Foliation.ActualMarkedObstructionRay
public import Thurston.Obstruction.MarkedCylinderCriterion
public import Thurston.Obstruction.MeromorphicCapChain
public import Thurston.Obstruction.LargeAnnuliNonrealisation
public import Thurston.Obstruction.ThreeMarkedCriterion
public import Thurston.Teichmuller.RegularComponents
public import Thurston.Teichmuller.RealisationUniqueness
public import Thurston.Teichmuller.ThreeMarkedUniqueness

@[expose] public section

/-! # The marked transcendental Thurston theorem with explicit geometric inputs -/

open Set Function Filter Topology SurfaceDynamics LiZhongQC
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section
namespace Thurston.TeichM

open LZBridge
universe u
variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S]
  [CompactSpace S] [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  {A : Finset S} {g : ℕ} {f : LocalMap S}

local notation "X" => puncturedOpens (MarkedStructure.markImage (MarkedStructure.base S) A)

/-- The vertical cylinders of the ray's initial differential have
distinct essential core classes. Their actual transverse heights
give weighted curves bounded by the ray's vertical foliation. -/
def VerticalCylinderGeometry (q : X → ℂ → ℂ) (G : SimpleClass A → ℝ≥0∞) : Prop :=
  Nonempty (FlatCylChart q) →
  ∃ (ι : Type u) (D : OriginalCylinderFamily (MarkedStructure.base S) A q ι) (_ : ι),
    Injective (fun j => (Quotient.mk _ (D.core j) : SimpleClass A)) ∧
      ∀ j β, ENNReal.ofReal (D.chart j).w * weightedCurve A 1 (Quotient.mk _ (D.core j)) β ≤ G β

/-- The exact marked-ray data available for the cylinder-free branch. -/
def CylinderFreeRayResult (h : PullbackHyp (A : Set S) f)
    (q : X → ℂ → ℂ) (G : SimpleClass A → ℝ≥0∞) (P : Prop) : Prop :=
  IsEmpty (FlatCylChart q) → quadDiffNorm q = 1 →
  ∀ (m : ℝ → MarkedStructure S) (C : ℝ≥0∞), C ≠ 0 → C ≠ ⊤ →
    (∀ k t, 0 ≤ t → normSq (h.pb^[k] (m t)) G ≤
      C * ENNReal.ofReal (Real.exp (-(2 * t)))) →
    (∀ k s t, 0 ≤ s → s ≤ t →
      MarkedStructure.teichDist (A : Set S) (h.pb^[k] (m s)) (h.pb^[k] (m t)) ≤ t - s) →
    (∀ k, 0 < normSq (h.pb^[k] (m 0)) G) →
    (∀ t ≥ 0, ∃ r : puncturedOpens ((m t).markImage A) → ℂ → ℂ,
      IsTeichmullerMap (((MarkedStructure.base S).puncturedMarking A).symm.trans ((m t).puncturedMarking A))
        q r (teichRayParameter t)) →
    P

/-- A finite meromorphic cap chain on the actual cylinder-free ray. -/
abbrev CylinderFreeCapGeometry (h : PullbackHyp (A : Set S) f)
    (q : X → ℂ → ℂ) (G : SimpleClass A → ℝ≥0∞) : Prop :=
  CylinderFreeRayResult h q G (Nonempty (MeromorphicCapChain h.forward))

/-- An ordinary obstruction obtained from the actual cylinder-free ray. -/
abbrev CylinderFreeObstructionGeometry (h : PullbackHyp (A : Set S) f)
    (q : X → ℂ → ℂ) (G : SimpleClass A → ℝ≥0∞) : Prop :=
  CylinderFreeRayResult h q G (HasThurstonObstruction h.forward)


/-- Conditional marked existence and uniqueness on a connected
surface. The two extraction cases use the actual Teichmüller ray.
The geometric inputs state large annuli, a bound on the number of disjoint essential curves, modulus
duality, and the measured-foliation and cylinder-free cap geometry. -/
theorem marked_transcendental_thurston_of_ray_obstructions
    (hg : HasGenus S g) (hex : ¬ IsExceptionalType g A.card 0)
    (h : PullbackHyp (A : Set S) f)
    (hdom : (f.source : Set S).Nonempty)
    (hIslands : ∀ x₀ ∈ (f.source : Set S), ∀ y ∉ (A : Set S),
      {x | x ∈ connectedComponentIn (f.source : Set S) x₀ ∧ f.totalize x = y}.Infinite)
    (hAnnuli : HasLargeMarkedAnnuli A)
    (hPack : CurveClassPackingBound A (3 * g + A.card - 3))
    (hDual : ∀ (m : MarkedStructure S) (γ : SimpleClass A),
      normSq m (weightedCurve A 1 γ) * γ.mod m = 1)
    (hMF : ¬ (g = 0 ∧ A.card = 3) →
      ∀ (e : admissibleQDInterior (baseStructure S A hg) ≃ₗ[ℝ]
        EuclideanSpace ℝ (Fin (Module.finrank ℝ (admissibleQDInterior (baseStructure S A hg)))))
        (o : TeichM S A hg hex), toLZTeich hg o = finiteTypeBaseClass hg A →
        ∃ M : MeasuredFoliationGeometry hg hex e o,
          ∀ v, quadDiffNorm (e.symm v).1 = 1 →
            let q := baseMarkedQuadraticDifferential (e.symm v).1
            let G := (M.vertical v).1
            VerticalCylinderGeometry q G ∧ CylinderFreeObstructionGeometry h q G) :
    (Nonempty (HolomorphicRealisation f (A : Set S)) ↔ ¬ HasThurstonObstruction h.forward) ∧
      ∀ R₁ R₂ : HolomorphicRealisation f (A : Set S),
        ∃! c : R₁.carrier ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ R₂.carrier,
          IsotopicToIdRel (A : Set S) ((R₁.markTarget.trans c.toHomeomorph).trans R₂.markTarget.symm) ∧
          (∀ u, R₂.markSource.symm (c u) ∈ (f.source : Set S) ↔
            R₁.markSource.symm u ∈ (f.source : Set S)) ∧
          ∀ u, R₁.markSource.symm u ∈ (f.source : Set S) →
            R₂.markTarget (f.totalize (R₂.markSource.symm (c u))) =
              c (R₁.markTarget (f.totalize (R₁.markSource.symm u))) := by
  by_cases hthree : g = 0 ∧ A.card = 3
  · have hg₀ : HasGenus S 0 := hthree.1 ▸ hg
    exact ⟨nonempty_holomorphicRealisation_iff_no_thurstonObstruction_of_three_marks hg₀ hthree.2 h,
      existsUnique_marked_biholomorphism_of_realisations_three_marks hg₀ hthree.2 h⟩
  obtain ⟨x₀, y, hy, hinf⟩ := exists_infinite_fibre_in_regular_component_of_islands h.continuous
    A.finite_toSet.isClosed h.isolated hIslands hdom
  refine ⟨⟨no_thurstonObstruction_of_realisation_of_large_annuli hg hex h hy hinf hAnnuli,
    fun hNo => ?_⟩, existsUnique_marked_biholomorphism_of_realisations hg hex h hy hinf⟩
  letI : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have hAc := A.finite_toSet.isClosed
  rcases pullback_fixed_or_unbounded hg hex h (isOpen_regDomain h.continuous hAc).connectedComponentIn
      isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
      (hasInfiniteSheets_of_infinite_fibre f h.continuous hAc h.singularValues hy hinf) with
    ⟨p, hp, -, -⟩ | hUnbounded
  · exact (Teich.exists_fixed_iff h).1 ⟨p, hp⟩
  · exfalso
    apply hNo
    have hσ : LipschitzWith 1 (pullbackM hg hex h) := LipschitzWith.of_dist_le_mul fun x y => by
      rw [NNReal.coe_one, one_mul]
      change Teich.dist (A : Set S) (Teich.pullback h x) (Teich.pullback h y) ≤ Teich.dist (A : Set S) x y
      exact Teich.dist_pullback_le h x y
    let x := (Teich.base S (A : Set S) : TeichM S A hg hex)
    obtain ⟨m, q, G, C, ⟨hCyl, hCap⟩, hunit, hq, hqne, hnull, hC, hCfin, hbound, hDist, hPositive, hRay⟩ :=
      exists_actual_marked_obstruction_ray_of_unbounded_orbit hg hex hthree
        (fun q G => VerticalCylinderGeometry q G ∧ CylinderFreeObstructionGeometry h q G)
        (hMF hthree) h hσ (hUnbounded x)
    rcases isEmpty_or_nonempty (FlatCylChart q) with hFree | hCylinder
    · exact hCap hFree hunit m C hC hCfin hbound hDist hPositive hRay
    · obtain ⟨ι, D, j, hDistinct, hWeighted⟩ := hCyl hCylinder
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

/-- Conditional marked existence and uniqueness on a connected
surface. The two extraction cases use the actual Teichmüller ray.
The geometric inputs state large annuli, a bound on the number of disjoint essential curves, modulus
duality, and the measured-foliation and cylinder-free cap geometry. -/
theorem marked_transcendental_thurston_of_geometry
    (hg : HasGenus S g) (hex : ¬ IsExceptionalType g A.card 0)
    (h : PullbackHyp (A : Set S) f)
    (hdom : (f.source : Set S).Nonempty)
    (hIslands : ∀ x₀ ∈ (f.source : Set S), ∀ y ∉ (A : Set S),
      {x | x ∈ connectedComponentIn (f.source : Set S) x₀ ∧ f.totalize x = y}.Infinite)
    (hAnnuli : HasLargeMarkedAnnuli A)
    (hPack : CurveClassPackingBound A (3 * g + A.card - 3))
    (hDual : ∀ (m : MarkedStructure S) (γ : SimpleClass A),
      normSq m (weightedCurve A 1 γ) * γ.mod m = 1)
    (hMF : ¬ (g = 0 ∧ A.card = 3) →
      ∀ (e : admissibleQDInterior (baseStructure S A hg) ≃ₗ[ℝ]
        EuclideanSpace ℝ (Fin (Module.finrank ℝ (admissibleQDInterior (baseStructure S A hg)))))
        (o : TeichM S A hg hex), toLZTeich hg o = finiteTypeBaseClass hg A →
        ∃ M : MeasuredFoliationGeometry hg hex e o,
          ∀ v, quadDiffNorm (e.symm v).1 = 1 →
            let q := baseMarkedQuadraticDifferential (e.symm v).1
            let G := (M.vertical v).1
            VerticalCylinderGeometry q G ∧ CylinderFreeCapGeometry h q G) :
    (Nonempty (HolomorphicRealisation f (A : Set S)) ↔ ¬ HasThurstonObstruction h.forward) ∧
      ∀ R₁ R₂ : HolomorphicRealisation f (A : Set S),
        ∃! c : R₁.carrier ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ R₂.carrier,
          IsotopicToIdRel (A : Set S) ((R₁.markTarget.trans c.toHomeomorph).trans R₂.markTarget.symm) ∧
          (∀ u, R₂.markSource.symm (c u) ∈ (f.source : Set S) ↔
            R₁.markSource.symm u ∈ (f.source : Set S)) ∧
          ∀ u, R₁.markSource.symm u ∈ (f.source : Set S) →
            R₂.markTarget (f.totalize (R₂.markSource.symm (c u))) =
              c (R₁.markTarget (f.totalize (R₁.markSource.symm u))) := by
  apply marked_transcendental_thurston_of_ray_obstructions hg hex h hdom hIslands hAnnuli hPack hDual
  intro hthree e o ho
  obtain ⟨M, hM⟩ := hMF hthree e o ho
  refine ⟨M, fun v hv => ?_⟩
  obtain ⟨hCyl, hCap⟩ := hM v hv
  refine ⟨hCyl, ?_⟩
  intro hFree hunit m C hC hCfin hbound hDist hPositive hRay
  obtain ⟨chain⟩ := hCap hFree hunit m C hC hCfin hbound hDist hPositive hRay
  exact chain.hasThurstonObstruction hg hex h

end Thurston.TeichM
