module

public import Thurston.Levy.MaximalCollarCylinder
public import Thurston.Levy.LongCylinderPacking
public import Thurston.Cylinder.MaximalDisjoint

@[expose] public section

/-! # The geometric separation of a cylinder at the long-cylinder threshold -/

open Set Topology LiZhongQC
open scoped Manifold ContDiff ENNReal
noncomputable section

namespace Thurston

/-- Maximal parallel cylinders in a punctured surface uniformised by the
disc have identical images if they meet. -/
theorem FlatCylChart.image_eq_of_inter_of_disc_cover
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    {P : Finset Y} {π : ℂ → Y} (hπ : MS.IsHoloDiscCover (P : Set Y) π)
    {q : puncturedOpens P → ℂ → ℂ} (hq : IsHolQuadDiff q) (D E : FlatCylChart q)
    (hD : D.IsMaximal) (hE : E.IsMaximal)
    (hi : (D.annulus.image ∩ E.annulus.image).Nonempty) :
    D.annulus.image = E.annulus.image := by
  rw [D.image_annulus, E.image_annulus] at hi ⊢
  exact D.image_eq_of_nonempty_inter_of_maximal hq
    (no_entire_natural_of_disc_cover hπ (U := puncturedOpens P) subset_rfl) E hD hE hi

/-- When transverse regular closed leaves detect intersection of their
classes, a maximal cylinder at the threshold is disjoint from every
longer maximal cylinder. The parallel case follows from disc
uniformisation and has no transverse-geodesic hypothesis. -/
theorem disjoint_maximal_flatCylinders_of_threshold
    {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S} (m : MarkedStructure S)
    {π : ℂ → m.carrier} (hπ : MS.IsHoloDiscCover (m.markImage A : Set _) π)
    {q : puncturedOpens (m.markImage A) → ℂ → ℂ} (hq : IsHolQuadDiff q)
    {v w : ℂ} (D : FlatCylChart (v • q)) (E : FlatCylChart (w • q))
    (hD : D.IsMaximal) (hE : E.IsMaximal) {K : ℝ≥0∞} (hK : 1 < K)
    (hmodD : D.annulus.mod = K) (hmodE : K < E.annulus.mod)
    (α β : CurveRep A)
    (hα : D.annulus.HasCore ((m.puncturedMarking A : C(_, _)).comp α.loop))
    (hβ : E.annulus.HasCore ((m.puncturedMarking A : C(_, _)).comp β.loop))
    (hcross : v ≠ w → (D.annulus.image ∩ E.annulus.image).Nonempty →
      SimpleClass.int (Quotient.mk _ α : SimpleClass A) (Quotient.mk _ β) ≠ 0) :
    Disjoint D.annulus.image E.annulus.image := by
  letI : T2Space m.carrier := m.marking.t2Space
  rw [Set.disjoint_iff_inter_eq_empty]
  by_contra h
  have hi := Set.nonempty_iff_ne_empty.2 h
  by_cases he : v = w
  · subst w
    have hn := FlatCylChart.image_eq_of_inter_of_disc_cover hπ
      ((holQuadDiffSubmodule _).smul_mem v hq) D E hD hE hi
    have hm := ConfAnnulus.mod_eq_of_image_eq hn
    exact hmodE.ne' (hm.symm.trans hmodD)
  · let c : SimpleClass A := Quotient.mk _ α
    let d : SimpleClass A := Quotient.mk _ β
    have hca : K ≤ c.mod m := hmodD ▸ le_iSup_of_le (D.annulus) (le_iSup_of_le hα le_rfl)
    have hda : K < d.mod m := hmodE.trans_le (le_iSup_of_le (E.annulus) (le_iSup_of_le hβ le_rfl))
    have hp : c.mod m ≤ c.mod m * d.mod m := by
      simpa only [mul_one] using mul_le_mul' (le_refl (c.mod m)) ((hK.trans hda).le)
    have hz := c.int_eq_zero_of_one_lt_mod_product m d (hK.trans_le (hca.trans hp))
    exact hcross he hi hz

end Thurston
