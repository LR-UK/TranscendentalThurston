module

public import Thurston.Topology.TwoPunctureCover
public import Thurston.Topology.ExtendCoverCoordinate
public import FunctionTheory.RiemannSphere.Basic
public import TauCeti.Analysis.Complex.RiemannSurface.PowerMap

@[expose] public section

/-! # Power-map coordinates for a sphere with two marks -/

open Set Function Topology OnePoint
open scoped Manifold

noncomputable section
namespace Thurston

def sphereEnds : Set (OnePoint ℂ) := {((0 : ℂ) : OnePoint ℂ), ∞}

private theorem ne_infty_of_mem_sphereEnds_compl (z : ↥sphereEndsᶜ) :
    (z : OnePoint ℂ) ≠ ∞ := by
  intro h
  apply z.2
  rw [h]
  simp [sphereEnds]

theorem affineChart_ne_zero_of_mem_sphereEnds_compl (z : ↥sphereEndsᶜ) :
    OnePoint.affineChart (z : OnePoint ℂ) ≠ 0 := by
  obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (ne_infty_of_mem_sphereEnds_compl z)
  rw [← hw, OnePoint.affineChart_coe]
  intro h
  apply z.2
  rw [← hw, h]
  simp [sphereEnds]

/-- The complement of zero and infinity is the punctured complex plane. -/
def puncturedComplexSphere : PuncturedComplex ≃ₜ ↥sphereEndsᶜ where
  toFun z := ⟨((z : ℂ) : OnePoint ℂ), by simp [sphereEnds, z.2]⟩
  invFun z := ⟨OnePoint.affineChart (z : OnePoint ℂ), affineChart_ne_zero_of_mem_sphereEnds_compl z⟩
  left_inv z := Subtype.ext (OnePoint.affineChart_coe (z : ℂ))
  right_inv z := by
    apply Subtype.ext
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (ne_infty_of_mem_sphereEnds_compl z)
    change ((OnePoint.affineChart (z : OnePoint ℂ) : ℂ) : OnePoint ℂ) = (z : OnePoint ℂ)
    rw [← hw, OnePoint.affineChart_coe]
  continuous_toFun := (OnePoint.continuous_coe.comp continuous_subtype_val).subtype_mk
    (fun z => by simp [sphereEnds, z.2])
  continuous_invFun := ((continuousOn_iff_continuous_domRestrict.1
    (OnePoint.affineChart.continuousOn.mono (by simp [OnePoint.affineChart_source, sphereEnds])))).subtype_mk
      affineChart_ne_zero_of_mem_sphereEnds_compl

@[simp]
theorem coe_puncturedComplexSphere (z : PuncturedComplex) :
    (puncturedComplexSphere z : OnePoint ℂ) = ((z : ℂ) : OnePoint ℂ) := rfl

/-- The sphere extension of a power, with optional inversion. -/
def sphereSignedPower (swap : Bool) (d : ℕ) : OnePoint ℂ → OnePoint ℂ :=
  if swap then RiemannSphere.invHomeomorph ∘ OnePoint.map (fun z : ℂ => z ^ d)
  else OnePoint.map (fun z : ℂ => z ^ d)

attribute [-instance] RiemannSphere.instChartedSpaceComplexOnePoint_functionTheory in
theorem continuous_sphereSignedPower (swap : Bool) {d : ℕ} (hd : 0 < d) :
    Continuous (sphereSignedPower swap d) := by
  have h := (TauCeti.RiemannSurface.mdifferentiable_onePointMap_pow hd.ne').continuous
  cases swap
  · exact h
  · exact RiemannSphere.invHomeomorph.continuous.comp h

theorem sphereSignedPower_punctured (swap : Bool) (d : ℕ) (z : PuncturedComplex) :
    sphereSignedPower swap d (puncturedComplexSphere z) =
      (puncturedComplexSphere (PuncturedComplex.signedPower swap d z) : OnePoint ℂ) := by
  cases swap
  · simp [sphereSignedPower, PuncturedComplex.signedPower]
  · simp [sphereSignedPower, PuncturedComplex.signedPower,
      zpow_neg, RiemannSphere.invHomeomorph_apply, RiemannSphere.inv_coe (pow_ne_zero _ z.2)]

/-- Each marked fibre of the model consists only of its marked point. -/
theorem preimage_sphereSignedPower_eq_singleton (swap : Bool) {d : ℕ} (hd : 0 < d)
    {a : OnePoint ℂ} (ha : a ∈ sphereEnds) :
    (sphereSignedPower swap d) ⁻¹' {sphereSignedPower swap d a} = {a} := by
  have hbase : (OnePoint.map (fun z : ℂ => z ^ d)) ⁻¹'
      {OnePoint.map (fun z : ℂ => z ^ d) a} = {a} := by
    have ha' : a = ((0 : ℂ) : OnePoint ℂ) ∨ a = ∞ := by simpa [sphereEnds] using ha
    rcases ha' with rfl | rfl
    · have h0 : OnePoint.map (fun z : ℂ => z ^ d) ((0 : ℂ) : OnePoint ℂ) =
          ((0 : ℂ) : OnePoint ℂ) := by
        change ((↑((0 : ℂ) ^ d)) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ)
        rw [zero_pow hd.ne']
      rw [h0]
      ext x
      induction x using OnePoint.rec <;> simp [hd.ne']
    · ext x
      induction x using OnePoint.rec <;> simp
  cases swap
  · exact hbase
  · ext x
    simpa [sphereSignedPower, RiemannSphere.invHomeomorph.injective.eq_iff] using Set.ext_iff.1 hbase x

/-- The restriction to the punctured plane in the fixed sphere coordinate. -/
def restrictedTwoMarkedMap (f : OnePoint ℂ → OnePoint ℂ) (hf : MapsTo f sphereEndsᶜ sphereEndsᶜ) :
    PuncturedComplex → PuncturedComplex :=
  fun z => puncturedComplexSphere.symm ⟨f (puncturedComplexSphere z), hf (puncturedComplexSphere z).2⟩

/-- A sphere covering with these two marked points has the signed power
model once its covering degree and end permutation are known. -/
theorem exists_twoMarked_sphere_power_coordinate
    {f : OnePoint ℂ → OnePoint ℂ} (hf : Continuous f) (hfC : MapsTo f sphereEndsᶜ sphereEndsᶜ)
    (hp : IsCoveringMap (restrictedTwoMarkedMap f hfC)) (swap : Bool) {d : ℕ} (hd : 0 < d)
    (x : (restrictedTwoMarkedMap f hfC) ⁻¹' {PuncturedComplex.one})
    (hcard : Nat.card ((restrictedTwoMarkedMap f hfC) ⁻¹' {PuncturedComplex.one}) = d)
    (hm : ∀ a ∈ sphereEnds, f a = sphereSignedPower swap d a) :
    ∃ E : OnePoint ℂ ≃ₜ OnePoint ℂ, (∀ a ∈ sphereEnds, E a = a) ∧
      sphereSignedPower swap d ∘ E = f := by
  obtain ⟨e, -, he⟩ := PuncturedComplex.exists_homeomorph_comp_signedPower_eq hp hd x hcard swap
  let E := puncturedComplexSphere.symm.trans (e.trans puncturedComplexSphere)
  have hc (z : ↥sphereEndsᶜ) : sphereSignedPower swap d (E z) = f z := by
    let w := puncturedComplexSphere.symm z
    have hw : PuncturedComplex.signedPower swap d (e w) = restrictedTwoMarkedMap f hfC w :=
      congrFun he w
    change sphereSignedPower swap d (puncturedComplexSphere (e w)) = f z
    rw [sphereSignedPower_punctured, hw]
    simp [restrictedTwoMarkedMap, w]
  have hend (a : OnePoint ℂ) (ha : a ∈ sphereEnds) :
      (sphereSignedPower swap d) ⁻¹' {f a} = {a} := by
    rw [hm a ha]
    exact preimage_sphereSignedPower_eq_singleton swap hd ha
  have hclosed : IsClosed sphereEnds := by
    unfold sphereEnds
    exact isClosed_singleton.union isClosed_singleton
  obtain ⟨E', hE', -, h⟩ := exists_homeomorph_extending_cover_coordinate
    hclosed hf (continuous_sphereSignedPower swap hd) E hc hend
  exact ⟨E', hE', h⟩

/-- The covering and degree assumptions may be expressed directly on
the sphere, using the ordinary fibre over one. -/
theorem exists_twoMarked_sphere_power_coordinate_of_coveringOn
    {f : OnePoint ℂ → OnePoint ℂ} (hf : Continuous f) (hs : Surjective f)
    (hpre : f ⁻¹' sphereEndsᶜ = sphereEndsᶜ) (hcover : IsCoveringMapOn f sphereEndsᶜ)
    (swap : Bool) {d : ℕ} (hd : 0 < d)
    (hcard : Nat.card (f ⁻¹' {((1 : ℂ) : OnePoint ℂ)}) = d)
    (hm : ∀ a ∈ sphereEnds, f a = sphereSignedPower swap d a) :
    ∃ E : OnePoint ℂ ≃ₜ OnePoint ℂ, (∀ a ∈ sphereEnds, E a = a) ∧
      sphereSignedPower swap d ∘ E = f := by
  have hfC : MapsTo f sphereEndsᶜ sphereEndsᶜ := by
    intro x hx
    change x ∈ f ⁻¹' sphereEndsᶜ
    rwa [hpre]
  let p := restrictedTwoMarkedMap f hfC
  let j := puncturedComplexSphere.trans (Homeomorph.setCongr hpre.symm)
  have hp : IsCoveringMap p :=
    (hcover.isCoveringMap_restrictPreimage.comp_homeomorph j).homeomorph_comp puncturedComplexSphere.symm
  have h₁ (z : PuncturedComplex) : p z = PuncturedComplex.one ↔
      f (puncturedComplexSphere z) = ((1 : ℂ) : OnePoint ℂ) := by
    change puncturedComplexSphere.symm ⟨_, _⟩ = _ ↔ _
    rw [Homeomorph.symm_apply_eq]
    exact Subtype.ext_iff
  have hmem (y : f ⁻¹' {((1 : ℂ) : OnePoint ℂ)}) : (y : OnePoint ℂ) ∈ sphereEndsᶜ := by
    rw [← hpre]
    change f y ∉ sphereEnds
    rw [show f y = ((1 : ℂ) : OnePoint ℂ) from y.2]
    simp [sphereEnds]
  let T : ↥(p ⁻¹' {PuncturedComplex.one}) ≃ ↥(f ⁻¹' {((1 : ℂ) : OnePoint ℂ)}) :=
    { toFun := fun z => ⟨puncturedComplexSphere z.1, (h₁ z.1).1 z.2⟩
      invFun := fun y => ⟨puncturedComplexSphere.symm ⟨y, hmem y⟩, (h₁ _).2 (by
        rw [puncturedComplexSphere.apply_symm_apply]
        exact y.2)⟩
      left_inv := fun z => Subtype.ext (puncturedComplexSphere.symm_apply_apply z.1)
      right_inv := fun y =>
        Subtype.ext (congrArg (fun z : ↥sphereEndsᶜ => (z : OnePoint ℂ))
          (puncturedComplexSphere.apply_symm_apply ⟨y, hmem y⟩)) }
  obtain ⟨y, hy⟩ := hs ((1 : ℂ) : OnePoint ℂ)
  exact exists_twoMarked_sphere_power_coordinate hf hfC hp swap hd (T.symm ⟨y, hy⟩)
    ((Nat.card_congr T).trans hcard) hm

end Thurston
