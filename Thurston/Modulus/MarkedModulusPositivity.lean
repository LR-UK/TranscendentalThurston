module

public import Thurston.Topology.PositiveCurveModulus
public import Thurston.Cylinder.RayTeichBase
public import Thurston.Foliation.NormCompactness

@[expose] public section

/-! # Positivity of marked simple curve modulus -/

open Set Metric LiZhongQC
open scoped Manifold ContDiff ENNReal

namespace Thurston

/-- An essential nonperipheral simple curve on a compact surface with a
holomorphic disc cover off the marks has an annular representative. -/
theorem curveMod_pos_of_isHoloDiscCover
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X] [CompactSpace X]
    {A : Finset X} {p : ℂ → X} (hp : MS.IsHoloDiscCover (A : Set X) p)
    (c : CurveRep A) : 0 < curveMod c.loop := by
  obtain ⟨w, hw, hpw⟩ := hp.surj (c.loop 1) (c.loop 1).2
  obtain ⟨L⟩ := hp.nonempty_dilationLift A.finite_toSet c.loop c.essential c.nonperipheral
    ⟨w, mem_ball_zero_iff.2 hw⟩ hpw
  exact L.curveMod_pos hp c.simple

/-- On every nonexceptional marked conformal structure, the modulus of
an essential nonperipheral simple class is strictly positive and finite. -/
theorem markedMod_mem_Ioo_of_curveRep
    {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    {g : ℕ} {A : Finset S} (hg : HasGenus S g) (hex : ¬ IsExceptionalType g A.card 0)
    (m : MarkedStructure S) (c : CurveRep A) : markedMod A m c.loop ∈ Ioo 0 ⊤ := by
  obtain ⟨p, hp⟩ := exists_isHoloDiscCover_marked m hg hex
  let e := m.puncturedMarking A
  let β := (e : C(puncturedOpens A, puncturedOpens (m.markImage A))).comp c.loop
  let hβ : CurveRep (m.markImage A) :=
    ⟨β, e.injective.comp c.simple, isEssentialLoop_comp_homeomorph e c.essential,
      not_isPeripheralLoop_puncturedMarking m c.nonperipheral⟩
  exact ⟨curveMod_pos_of_isHoloDiscCover hp hβ,
    curveMod_lt_top_puncturedOpens hp β hβ.essential hβ.nonperipheral⟩

/-- The positive finite modulus bounds descend to unoriented classes. -/
theorem SimpleClass.mod_mem_Ioo
    {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    {g : ℕ} {A : Finset S} (hg : HasGenus S g) (hex : ¬ IsExceptionalType g A.card 0)
    (m : MarkedStructure S) (β : SimpleClass A) : β.mod m ∈ Ioo 0 ⊤ := by
  induction β using Quotient.inductionOn with
  | h c => exact markedMod_mem_Ioo_of_curveRep hg hex m c

/-- Every intersection coordinate of a finite-norm foliation is finite
on a nonexceptional marked surface. -/
theorem coordinate_ne_top_of_normSq_ne_top_of_nonexceptional
    {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    {g : ℕ} {A : Finset S} (hg : HasGenus S g) (hex : ¬ IsExceptionalType g A.card 0)
    (m : MarkedStructure S) {F : SimpleClass A → ℝ≥0∞} (hF : normSq m F ≠ ⊤)
    (β : SimpleClass A) : F β ≠ ⊤ :=
  coordinate_ne_top_of_normSq_ne_top m hF β (ne_of_gt (β.mod_mem_Ioo hg hex m).1)

end Thurston
