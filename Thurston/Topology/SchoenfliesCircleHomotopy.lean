module

public import Thurston.Topology.CircleHomotopyEquivalence
public import Thurston.Topology.NullhomotopicLift
public import TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies
public import TauCeti.Topology.Homotopy.PuncturedStarConvex

@[expose] public section

/-! # Jordan circles about a puncture have the same unoriented class -/

open Set Function Metric Topology TauCeti
open scoped ContinuousMap

noncomputable section
namespace Thurston

/-- A parametrised Jordan circle and any point strictly inside it
give a homotopy equivalence from the circle to the punctured plane. -/
theorem exists_circleHomotopyEquiv_of_mem_inside_jordan
    (c : C(Circle, ℂ)) (hc : Injective c) {p : ℂ} (hp : p ∈ filledHull (range c) \ range c) :
    ∃ E : Circle ≃ₕ ↥({p}ᶜ : Set ℂ), ∀ t, (E t : ℂ) = c t := by
  obtain ⟨e, he₀, heS, -, -⟩ :=
    (isJordanCurve_range c.continuous hc).exists_homeomorph_image_sphere_of_mem hp
  let g (t : Circle) : Circle := ⟨e.symm (c t), by
    have hm : c t ∈ e '' sphere (0 : ℂ) 1 := heS.symm ▸ mem_range_self t
    obtain ⟨w, hw, h⟩ := hm
    rw [← h, e.symm_apply_apply]
    exact hw⟩
  have hg : Continuous g := (e.symm.continuous.comp c.continuous).subtype_mk (fun t => (g t).2)
  have hinj : Injective g := fun _ _ h =>
    hc (e.symm.injective (congrArg Subtype.val h))
  have hsurj : Surjective g := by
    intro w
    have hm : e w ∈ range c := heS ▸ mem_image_of_mem e w.2
    obtain ⟨t, ht⟩ := hm
    exact ⟨t, Subtype.ext (e.symm_apply_eq.2 ht)⟩
  let H := (Equiv.ofBijective g ⟨hinj, hsurj⟩).toHomeomorphOfContinuousClosed hg hg.isClosedMap
  let e' : ↥({(0 : ℂ)}ᶜ : Set ℂ) ≃ₜ ↥({p}ᶜ : Set ℂ) :=
    e.subtype fun x => by
      simp only [mem_compl_iff, mem_singleton_iff]
      rw [← he₀, e.injective.eq_iff]
  let R := (complSingletonHomotopyEquivSphere (0 : ℂ)).symm
  refine ⟨(H.toHomotopyEquiv.trans R).trans e'.toHomotopyEquiv, fun t => ?_⟩
  let w : ↥(sphere (0 : ℂ) 1) := H t
  have hw : ((R w : ↥({(0 : ℂ)}ᶜ : Set ℂ)) : ℂ) = (w : ℂ) := by
    simpa only [add_zero] using coe_complSingletonHomotopyEquivSphere_symm_apply (0 : ℂ) w
  change e ((R w : ↥({(0 : ℂ)}ᶜ : Set ℂ)) : ℂ) = c t
  exact (congrArg e hw).trans (e.apply_symm_apply (c t))

/-- In the plane punctured at a common interior point, two Jordan
circles represent the same unoriented free homotopy class. -/
theorem unorientedHomotopic_of_jordan_around_point
    {p : ℂ} (c d : C(Circle, ↥({p}ᶜ : Set ℂ)))
    (hc : Injective (fun t => (c t : ℂ))) (hd : Injective (fun t => (d t : ℂ)))
    (hpc : p ∈ filledHull (range (fun t => (c t : ℂ))) \ range (fun t => (c t : ℂ)))
    (hpd : p ∈ filledHull (range (fun t => (d t : ℂ))) \ range (fun t => (d t : ℂ))) :
    UnorientedHomotopic c d := by
  let c₀ : C(Circle, ℂ) := ⟨fun t => c t, continuous_subtype_val.comp c.continuous⟩
  let d₀ : C(Circle, ℂ) := ⟨fun t => d t, continuous_subtype_val.comp d.continuous⟩
  obtain ⟨C, hC⟩ := exists_circleHomotopyEquiv_of_mem_inside_jordan c₀ hc hpc
  obtain ⟨D, hD⟩ := exists_circleHomotopyEquiv_of_mem_inside_jordan d₀ hd hpd
  have heC : C.toFun = c := ContinuousMap.ext fun t => Subtype.ext (hC t)
  have heD : D.toFun = d := ContinuousMap.ext fun t => Subtype.ext (hD t)
  rw [← heC, ← heD]
  let E := C.trans D.symm
  have hcomp : (D.toFun.comp E.toFun).Homotopic C.toFun := by
    convert D.right_inv.comp (ContinuousMap.Homotopic.refl C.toFun) using 1 <;> ext t <;> rfl
  rcases unorientedHomotopic_id_of_circleHomotopyEquiv E with h | h
  · left
    exact hcomp.symm.trans (by simpa using (ContinuousMap.Homotopic.refl D.toFun).comp h)
  · right
    exact hcomp.symm.trans (by simpa [reverseLoop, ContinuousMap.comp_assoc] using
      (ContinuousMap.Homotopic.refl D.toFun).comp h)

end Thurston
