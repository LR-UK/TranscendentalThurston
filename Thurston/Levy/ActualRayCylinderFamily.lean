module

public import Thurston.Levy.MarkedRayCylinderFamily
public import Thurston.Levy.FiniteLongMaximalCylinders
public import Thurston.Teichmuller.MarkedPlaneCovers

@[expose] public section

/-! # Finite long-cylinder families on the actual marked ray -/

open Set Function Topology MeasureTheory LiZhongQC
open scoped Manifold ContDiff ENNReal NNReal
noncomputable section
namespace Thurston

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S} {g : ℕ}

/-- The topological types after filling one mark are covered by the
checked uniformisation result. This leaves only the classical flat
disc and annular band facts in the geometric input to packing. -/
theorem exists_actual_long_cylinder_family
    (hg : HasGenus S g) (hex : ¬ IsExceptionalType g A.card 0)
    (hthree : ¬ (g = 0 ∧ A.card = 3))
    (m₀ : MarkedStructure S) (m : ℝ≥0 → MarkedStructure S)
    {q : puncturedOpens (m₀.markImage A) → ℂ → ℂ} (hNo : IsEmpty (FlatCylChart q))
    (r : ∀ t, puncturedOpens ((m t).markImage A) → ℂ → ℂ)
    (hT : ∀ t, IsTeichmullerMap ((m₀.puncturedMarking A).symm.trans ((m t).puncturedMarking A))
      q (r t) (teichRayParameter t))
    (b : ℝ≥0 → ℂ) (hb : ∀ t, b t ≠ 0) {K₀ : ℝ} (hK₀ : 1 < K₀)
    {d : ℕ} (hPack : CurveClassPackingBound A d)
    (hAngle : ∀ t : ℝ≥0, ∀ v : ℂ, ‖v‖ = 1 → FlatDiscAngleFormula (v • (b t • r t)))
    (hBands : ∀ t : ℝ≥0, HasConformalBandsBetweenFlatCores (b t • r t))
    [MeasurableSpace (puncturedOpens (m₀.markImage A))]
    [BorelSpace (puncturedOpens (m₀.markImage A))] :
    let X := puncturedOpens (m₀.markImage A)
    let T (t : ℝ≥0) := (m₀.puncturedMarking A).symm.trans ((m t).puncturedMarking A)
    ∃ cyl : ℝ → Finset (Set X),
      (∀ t, (cyl t).card ≤ d) ∧ (∀ t C, C ∈ cyl t → MeasurableSet C) ∧
      (∀ t : ℝ≥0, (⋃ C ∈ cyl t, C) =
        (T t).symm '' longMaximalFlatCylinderRegion (b t • r t) (ENNReal.ofReal K₀)) ∧
      ∀ t, ∀ C ∈ cyl t, ∃ B a e : ℝ, 0 < B ∧ a ≠ 0 ∧ K₀ < tiltedMod B a e t ∧
        ∀ u, t < u → tiltedMod B a e u = K₀ → Disjoint C (⋃ C' ∈ cyl u, C') := by
  classical
  apply exists_longCylinderFamily_in_marking hg hex m₀ m hNo r hT b hb hK₀
  intro t
  let M := m t
  letI : T2Space M.carrier := M.marking.t2Space
  letI : ConnectedSpace M.carrier := M.marking.surjective.connectedSpace M.marking.continuous
  letI : CompactSpace M.carrier := M.marking.compactSpace
  have hG : HasGenus M.carrier g := hasGenus_of_homeomorph hg (X := LZBridge.closedRS M.carrier) M.marking
  have hCard : (M.markImage A).card = A.card := Finset.card_image_of_injective _ M.marking.injective
  have hHex : ¬ IsExceptionalType g (M.markImage A).card 0 := by rwa [hCard]
  have h3 : ¬ (g = 0 ∧ (M.markImage A).card = 3) := by rwa [hCard]
  obtain ⟨π, hπ⟩ := M.exists_isHoloDiscCover_image hg hex A rfl
  have hπ' : MS.IsHoloDiscCover (M.markImage A : Set M.carrier) π := by
    simpa only [MarkedStructure.markImage, Finset.coe_image] using hπ
  have hK : 1 < ENNReal.ofReal K₀ := by
    simpa only [ENNReal.ofReal_one] using (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hK₀)).2 hK₀
  exact exists_finite_long_maximal_flatCylinder_images M hπ'
    (fun a ha => Or.inr (exists_plane_covers_of_erase_mark (M.markImage A) hG hHex h3 a ha))
    ((holQuadDiffSubmodule _).smul_mem (b t) (hT t).terminal) (hAngle t) (hBands t) hK hPack

end Thurston