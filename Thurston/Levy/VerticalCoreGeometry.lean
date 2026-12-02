module

public import Thurston.Levy.ConformalCoreClassUniqueness
public import Thurston.Levy.PeripheralCylinderGaussBonnet
public import Thurston.Levy.MaximalCollarCylinder
public import Thurston.Teichmuller.MarkedPlaneCovers
public import Thurston.Teichmuller.DescentDischarge

@[expose] public section

/-! # Essential and distinct cores of the original vertical cylinders -/

open Set Function Topology LiZhongQC
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Thurston

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] {P : Finset X}

private theorem FlatCylChart.cast_core_image {q q' : puncturedOpens P → ℂ → ℂ}
    (h : q = q') (D : FlatCylChart q) :
    let E : FlatCylChart q' := cast (congrArg FlatCylChart h) D
    E.annulus.core = D.annulus.core ∧ E.annulus.image = D.annulus.image ∧ (E.IsMaximal ↔ D.IsMaximal) := by
  subst q'
  simp

/-- In a single direction, maximal cylinders with homotopic cores
have equal images, with no lower bound on their moduli. -/
theorem parallel_maximal_cylinder_image_eq_of_core_homotopic
    {π : ℂ → X} (hπ : MS.IsHoloDiscCover (P : Set X) π)
    {q : puncturedOpens P → ℂ → ℂ} (hq : IsHolQuadDiff q)
    (hBands : HasConformalBandsBetweenFlatCores q)
    (D E : FlatCylChart q) (hD : D.IsMaximal) (hE : E.IsMaximal)
    (hCore : UnorientedHomotopic D.annulus.core E.annulus.core) :
    D.F '' flatStrip D.w = E.F '' flatStrip E.w := by
  by_cases hInter : (D.F '' flatStrip D.w ∩ E.F '' flatStrip E.w).Nonempty
  · exact D.image_eq_of_nonempty_inter_of_maximal hq
      (no_entire_natural_of_disc_cover hπ (U := puncturedOpens P) subset_rfl) E hD hE hInter
  · exfalso
    have hEq : q = (1 : ℂ) • q := (one_smul _ _).symm
    let D' : FlatCylChart ((1 : ℂ) • q) := cast (congrArg FlatCylChart hEq) D
    let E' : FlatCylChart ((1 : ℂ) • q) := cast (congrArg FlatCylChart hEq) E
    obtain ⟨hDc, hDi, hDm⟩ := D.cast_core_image hEq
    obtain ⟨hEc, hEi, hEm⟩ := E.cast_core_image hEq
    change D'.annulus.core = D.annulus.core at hDc
    change E'.annulus.core = E.annulus.core at hEc
    change D'.annulus.image = D.annulus.image at hDi
    change E'.annulus.image = E.annulus.image at hEi
    have hSep : Disjoint D'.annulus.image E'.annulus.image := by
      rw [hDi, hEi, D.image_annulus, E.image_annulus, Set.disjoint_iff_inter_eq_empty]
      exact Set.not_nonempty_iff_eq_empty.mp hInter
    have hCore' : UnorientedHomotopic D'.annulus.core E'.annulus.core := by rwa [hDc, hEc]
    obtain ⟨B⟩ := hBands D' E' hSep hCore'
    exact not_disjoint_maximal_cylinders_of_conformal_band hπ hq norm_one norm_one D' E'
      (hDm.mpr hD) (hEm.mpr hE) B hSep

/-- A finite-area vertical differential carrying any cylinder yields
a nonempty family of maximal cylinders with distinct essential cores. -/
theorem exists_nonempty_maximal_vertical_family
    {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
    [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    {A : Finset S} {g : ℕ} (hg : HasGenus S g) (hex : ¬ IsExceptionalType g A.card 0)
    (hthree : ¬ (g = 0 ∧ A.card = 3)) (m : MarkedStructure S)
    {q : puncturedOpens (m.markImage A) → ℂ → ℂ} (hq : IsHolQuadDiff q)
    (hfin : quadDiffNorm q ≠ ⊤) (hAngle : FlatDiscAngleFormula q)
    (hBands : HasConformalBandsBetweenFlatCores q) (B : FlatCylChart q) :
    ∃ (D : OriginalCylinderFamily m A q (MaximalCylinderImages q))
      (_ : MaximalCylinderImages q), Injective (fun j => (Quotient.mk _ (D.core j) : SimpleClass A)) := by
  classical
  letI : T2Space m.carrier := m.marking.t2Space
  letI : ConnectedSpace m.carrier := m.marking.surjective.connectedSpace m.marking.continuous
  letI : CompactSpace m.carrier := m.marking.compactSpace
  letI : SecondCountableTopology (puncturedOpens (m.markImage A)) := (m.puncturedMarking A).symm.secondCountableTopology
  letI : Nonempty (puncturedOpens (m.markImage A)) := ⟨B.F 0⟩
  have hG : HasGenus m.carrier g := hasGenus_of_homeomorph hg (X := LZBridge.closedRS m.carrier) m.marking
  have hCard : (m.markImage A).card = A.card := Finset.card_image_of_injective _ m.marking.injective
  have hHex : ¬ IsExceptionalType g (m.markImage A).card 0 := by rwa [hCard]
  have h3 : ¬ (g = 0 ∧ (m.markImage A).card = 3) := by rwa [hCard]
  obtain ⟨π, hπ⟩ := m.exists_isHoloDiscCover_image hg hex A rfl
  have hπ' : MS.IsHoloDiscCover (m.markImage A : Set m.carrier) π := by
    simpa only [MarkedStructure.markImage, Finset.coe_image] using hπ
  have hFill := fun a ha => Or.inr (a := ∃ p : ℂ → m.carrier, MS.IsHoloDiscCover
    ((m.markImage A : Set m.carrier) \ {a}) p)
    (exists_plane_covers_of_erase_mark (m.markImage A) hG hHex h3 a ha)
  obtain ⟨D, hD⟩ := exists_originalCylinderFamily m A
    (fun E _ => ⟨E.isEssentialLoop_core_of_holoDiscCover hπ' hq,
      E.not_isPeripheralLoop_core_of_flatDiscAngleFormula hπ' hFill hq hAngle⟩)
    (parallel_maximal_cylinder_image_eq_of_core_homotopic hπ' hq hBands)
  let Y := puncturedOpens (m.markImage A)
  obtain ⟨x, P, hP, -⟩ := s82cmp_exists_chartPartition (fun y : Y => (chartAt ℂ y).source)
    (fun y => (chartAt ℂ y).open_source) (fun y => mem_chart_source ℂ y) (fun _ => subset_rfl)
  have hm (y : Y) : MeasurableSet {z | z ∈ (chartAt ℂ y).target ∧ (chartAt ℂ y).symm z ∈ (univ : Set Y)} := by
    simpa using (chartAt ℂ y).open_target.measurableSet
  have he : densityArea (flatDensity q univ) = quadDiffNorm q := by
    rw [densityArea_flatDensity_eq_partition hP hm (isDensityFamily_flatDensity hq hm)]
    unfold quadDiffNorm
    simpa only [inter_univ, one_mul] using (s26v_surfaceIntegral_eq_tsum hq (fun _ => 1) hP).symm
  obtain ⟨E, -, -, -, hE⟩ := B.exists_maximal_containing_of_finite_area hq hP (he.symm ▸ hfin)
  exact ⟨D, ⟨E.F '' flatStrip E.w, E, hE, rfl⟩, hD⟩

end Thurston