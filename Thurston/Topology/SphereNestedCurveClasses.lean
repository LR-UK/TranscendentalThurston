module

public import Thurston.Topology.SphereCurvePacking
public import Thurston.Topology.SchoenfliesCircleHomotopy
public import Thurston.Topology.ClosedJordanBand
import Thurston.Teichmuller.LZBridge

@[expose] public section

/-! # Equal enclosed marks give parallel classes for disjoint sphere curves -/

open Set Function Metric Topology TauCeti OnePoint LiZhongQC
open scoped Classical

noncomputable section
namespace Thurston

private theorem point_not_on_marked_planeLoop
    {A : Finset (OnePoint ℂ)} (γ : CurveRep A) (c : C(Circle, ℂ))
    (hc : ∀ t, (c t : OnePoint ℂ) = (γ.loop t : OnePoint ℂ))
    {z : ℂ} (hz : (z : OnePoint ℂ) ∈ A) : z ∉ range c := by
  rintro ⟨t, rfl⟩
  exact (γ.loop t).2 ((hc t) ▸ hz)

private theorem unorientedHomotopic_of_nested_planar_equal_enclosed_marks
    {A : Finset (OnePoint ℂ)} (γ δ : CurveRep A) (c d : C(Circle, ℂ))
    (hc : ∀ t, (c t : OnePoint ℂ) = (γ.loop t : OnePoint ℂ))
    (hd : ∀ t, (d t : OnePoint ℂ) = (δ.loop t : OnePoint ℂ))
    (hDC : range d ⊆ filledHull (range c) \ range c)
    (hmarks : enclosedMarksOfPlaneLoop A c = enclosedMarksOfPlaneLoop A d) :
    UnorientedHomotopic γ.loop δ.loop := by
  have hic : Injective c := fun s t h => γ.simple (Subtype.ext (by rw [← hc, ← hc, h]))
  have hid : Injective d := fun s t h => δ.simple (Subtype.ext (by rw [← hd, ← hd, h]))
  have hJC := isJordanCurve_range c.continuous hic
  have hJD := isJordanCurve_range d.continuous hid
  have hIn := filledHull_subset_inside hJC hJD hDC
  have hcard := (two_le_card_marks_each_side_of_planar_essential δ d hd).1
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (zero_lt_two.trans_le hcard)
  obtain ⟨haA, p, hpD, rfl⟩ := Finset.mem_filter.1 ha
  have hpc : p ∈ filledHull (range c) \ range c := hIn hpD
  have hpd : p ∈ filledHull (range d) \ range d :=
    ⟨hpD, point_not_on_marked_planeLoop δ d hd haA⟩
  let P := ↥({p}ᶜ : Set ℂ)
  let c' : C(Circle, P) :=
    ⟨fun t => ⟨c t, fun h => hpc.2 ⟨t, h⟩⟩,
      c.continuous.subtype_mk (fun t h => hpc.2 ⟨t, h⟩)⟩
  let d' : C(Circle, P) :=
    ⟨fun t => ⟨d t, fun h => hpd.2 ⟨t, h⟩⟩,
      d.continuous.subtype_mk (fun t h => hpd.2 ⟨t, h⟩)⟩
  have hHom : UnorientedHomotopic c' d' :=
    unorientedHomotopic_of_jordan_around_point c' d' hic hid hpc hpd
  let B := filledHull (range c) \ (filledHull (range d) \ range d)
  obtain ⟨R, hR⟩ := exists_retraction_closed_nested_jordan_band hJC hJD hDC hpd
  have hfree (z : B) : ((z : ℂ) : OnePoint ℂ) ∉ A := by
    intro hz
    have hzC : ((z : ℂ) : OnePoint ℂ) ∈ enclosedMarksOfPlaneLoop A c :=
      Finset.mem_filter.2 ⟨hz, mem_image_of_mem _ z.2.1⟩
    have hzD := hmarks ▸ hzC
    obtain ⟨-, y, hy, he⟩ := Finset.mem_filter.1 hzD
    have hyz : y = (z : ℂ) := OnePoint.coe_injective he
    exact z.2.2 ⟨hyz ▸ hy, point_not_on_marked_planeLoop δ d hd hz⟩
  let j : C(B, puncturedOpens A) :=
    ⟨fun z => ⟨((z : ℂ) : OnePoint ℂ), (LZBridge.mem_puncturedOpens_iff _ _).2 (hfree z)⟩,
      (OnePoint.continuous_coe.comp continuous_subtype_val).subtype_mk
        (fun z => (LZBridge.mem_puncturedOpens_iff _ _).2 (hfree z))⟩
  let J := j.comp R
  have hC' : J.comp c' = γ.loop := by
    ext t
    have ht : c t ∈ B := ⟨subset_filledHull (mem_range_self t),
      fun h => (hIn h.1).2 (mem_range_self t)⟩
    change (((R (c' t) : B) : ℂ) : OnePoint ℂ) = (γ.loop t : OnePoint ℂ)
    rw [hR (c' t) ht]
    exact hc t
  have hD' : J.comp d' = δ.loop := by
    ext t
    have ht : d t ∈ B := ⟨(hDC (mem_range_self t)).1, fun h => h.2 (mem_range_self t)⟩
    change (((R (d' t) : B) : ℂ) : OnePoint ℂ) = (δ.loop t : OnePoint ℂ)
    rw [hR (d' t) ht]
    exact hd t
  rw [← hC', ← hD']
  rcases hHom with h | h
  · exact Or.inl ((ContinuousMap.Homotopic.refl J).comp h)
  · exact Or.inr (by simpa only [reverseLoop, ContinuousMap.comp_assoc] using
      (ContinuousMap.Homotopic.refl J).comp h)

/-- Two disjoint planar representatives enclosing the same set of
marks in a marked sphere have the same unoriented class. -/
theorem unorientedHomotopic_of_disjoint_planar_equal_enclosed_marks
    {A : Finset (OnePoint ℂ)} (γ δ : CurveRep A) (c d : C(Circle, ℂ))
    (hc : ∀ t, (c t : OnePoint ℂ) = (γ.loop t : OnePoint ℂ))
    (hd : ∀ t, (d t : OnePoint ℂ) = (δ.loop t : OnePoint ℂ))
    (hdisj : Disjoint (range c) (range d))
    (hmarks : enclosedMarksOfPlaneLoop A c = enclosedMarksOfPlaneLoop A d) :
    UnorientedHomotopic γ.loop δ.loop := by
  have hic : Injective c := fun s t h => γ.simple (Subtype.ext (by rw [← hc, ← hc, h]))
  have hid : Injective d := fun s t h => δ.simple (Subtype.ext (by rw [← hd, ← hd, h]))
  have hcard := (two_le_card_marks_each_side_of_planar_essential γ c hc).1
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (zero_lt_two.trans_le hcard)
  have ha' := hmarks ▸ ha
  obtain ⟨-, p, hpC, rfl⟩ := Finset.mem_filter.1 ha
  obtain ⟨-, p', hpD, he⟩ := Finset.mem_filter.1 ha'
  have hpD' : p ∈ filledHull (range d) := (OnePoint.coe_injective he) ▸ hpD
  rcases jordan_nested_of_disjoint (isJordanCurve_range c.continuous hic)
      (isJordanCurve_range d.continuous hid) hdisj hpC hpD' with h | h
  · exact unorientedHomotopic_of_nested_planar_equal_enclosed_marks γ δ c d hc hd h hmarks
  · exact (unorientedHomotopic_of_nested_planar_equal_enclosed_marks δ γ d c hd hc h hmarks.symm).symm

/-- A family of pairwise disjoint essential representatives of
distinct sphere classes contains at most `p - 3` members. -/
theorem sphere_curvePacking_of_disjoint_distinct_representatives
    {A : Finset (OnePoint ℂ)} (hinf : OnePoint.infty ∈ A)
    {n : ℕ} (γ : Fin n → CurveRep A) (c : Fin n → C(Circle, ℂ))
    (hc : ∀ i t, (c i t : OnePoint ℂ) = ((γ i).loop t : OnePoint ℂ))
    (hdisj : ∀ i j, i ≠ j → Disjoint (range (c i)) (range (c j)))
    (hclasses : Injective (fun i => (Quotient.mk _ (γ i) : SimpleClass A))) :
    n ≤ A.card - 3 := by
  refine sphere_curvePacking_of_disjoint_plane_representatives hinf γ c hc hdisj ?_
  intro i j h
  by_contra hij
  exact hij (hclasses (Quotient.sound
    (unorientedHomotopic_of_disjoint_planar_equal_enclosed_marks (γ i) (γ j) (c i) (c j)
      (hc i) (hc j) (hdisj i j hij) h)))

/-- Use the affine chart away from the reference mark at infinity to
count a disjoint set of distinct essential sphere circles. -/
theorem sphere_curvePacking_of_disjoint_marked_representatives
    {A : Finset (OnePoint ℂ)} (hinf : OnePoint.infty ∈ A)
    {n : ℕ} (γ : Fin n → CurveRep A)
    (hdisj : ∀ i j, i ≠ j → Disjoint (range (γ i).loop) (range (γ j).loop))
    (hclasses : Injective (fun i => (Quotient.mk _ (γ i) : SimpleClass A))) :
    n ≤ A.card - 3 := by
  have ha (i : Fin n) (t : Circle) :
      ((γ i).loop t : OnePoint ℂ) ∈ (OnePoint.affineChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ).source := by
    rw [OnePoint.affineChart_source]
    intro h
    apply ((γ i).loop t).2
    rw [show ((γ i).loop t : OnePoint ℂ) = OnePoint.infty from h]
    exact hinf
  let c (i : Fin n) : C(Circle, ℂ) :=
    ⟨fun t => OnePoint.affineChart ((γ i).loop t : OnePoint ℂ),
      OnePoint.affineChart.continuousOn.comp_continuous
        (continuous_subtype_val.comp (γ i).loop.continuous) (ha i)⟩
  have hc (i : Fin n) (t : Circle) : (c i t : OnePoint ℂ) = ((γ i).loop t : OnePoint ℂ) := by
    change (↑(OnePoint.affineChart ((γ i).loop t : OnePoint ℂ)) : OnePoint ℂ) = (γ i).loop t
    rw [← OnePoint.affineChart_symm_apply, OnePoint.affineChart.left_inv (ha i t)]
  refine sphere_curvePacking_of_disjoint_distinct_representatives hinf γ c hc ?_ hclasses
  intro i j hij
  apply Set.disjoint_left.2
  rintro z ⟨s, hsz⟩ ⟨t, htz⟩
  have h : (γ i).loop s = (γ j).loop t :=
    Subtype.ext ((hc i s).symm.trans ((congrArg OnePoint.some (hsz.trans htz.symm)).trans (hc j t)))
  exact Set.disjoint_left.1 (hdisj i j hij) (mem_range_self s) ⟨t, h.symm⟩

end Thurston
