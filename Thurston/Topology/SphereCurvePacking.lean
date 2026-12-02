module

public import Thurston.Topology.MarkedDiscComponents
public import Thurston.Topology.JordanExteriorDisc
public import Thurston.Topology.PlanarBand
public import Thurston.Combinatorics.LaminarFamilyPacking

@[expose] public section

/-! # The count of disjoint essential circles on a marked sphere -/

open Set Metric Function Topology TauCeti OnePoint
open scoped Classical

noncomputable section
namespace Thurston

/-- Marks on the bounded side of a loop in a sphere coordinate with
the reference mark at infinity. -/
def enclosedMarksOfPlaneLoop (A : Finset (OnePoint ℂ)) (c : C(Circle, ℂ)) :
    Finset (OnePoint ℂ) :=
  A.filter fun x => x ∈ OnePoint.some '' filledHull (range c)

/-- Both closed complementary discs of an essential circle contain at
least two marks. -/
theorem two_le_card_marks_each_side_of_planar_essential
    {A : Finset (OnePoint ℂ)} (γ : CurveRep A) (c : C(Circle, ℂ))
    (hc : ∀ t, (c t : OnePoint ℂ) = (γ.loop t : OnePoint ℂ)) :
    2 ≤ (enclosedMarksOfPlaneLoop A c).card ∧
      2 ≤ (A.filter fun x => x ∈ (OnePoint.some '' (filledHull (range c) \ range c))ᶜ).card := by
  have hi : Injective c := fun _ _ h => γ.simple (Subtype.ext (by rw [← hc, ← hc, h]))
  have hC : IsJordanCurve (range c) := isJordanCurve_range c.continuous hi
  have hR : OnePoint.some '' range c = range (fun t => (γ.loop t : OnePoint ℂ)) := by
    rw [← range_comp]
    exact congrArg range (funext hc)
  obtain ⟨e, heB, -, heD⟩ := hC.exists_homeomorph_image_sphere
  let Φ : ℂ → OnePoint ℂ := OnePoint.some ∘ e
  have hI (U : Set ℂ) : Φ '' U = OnePoint.some '' (e '' U) := by
    simp only [Set.image_image, Φ, Function.comp_apply]
  have hΦS : Φ '' sphere 0 1 = range (fun t => (γ.loop t : OnePoint ℂ)) := by
    rw [hI, heB, hR]
  have hΦD : Φ '' closedBall 0 1 = OnePoint.some '' filledHull (range c) := by
    rw [hI, heD]
  have hin := two_le_card_marks_of_disc_boundary γ (Φ := Φ) (OnePoint.continuous_coe.comp e.continuous)
    (OnePoint.coe_injective.comp e.injective).injOn hΦS
  obtain ⟨Ψ, hΨ, hiΨ, hΨD, hΨS⟩ := exists_closed_exterior_jordan_disc hC
  have hout := two_le_card_marks_of_disc_boundary γ hΨ hiΨ.injOn (hΨS.trans hR)
  have hIn : (A.filter fun x => x ∈ Φ '' closedBall 0 1) = enclosedMarksOfPlaneLoop A c := by
    ext x
    simp only [Finset.mem_filter, enclosedMarksOfPlaneLoop, hΦD]
  have hOut : (A.filter fun x => x ∈ Ψ '' closedBall 0 1) =
      (A.filter fun x => x ∈ (OnePoint.some '' (filledHull (range c) \ range c))ᶜ) := by
    ext x
    simp only [Finset.mem_filter, hΨD]
  exact ⟨hIn ▸ hin, hOut ▸ hout⟩

/-- In the reference coordinate, disjoint representatives with
distinct enclosed mark sets satisfy the sharp sphere packing bound. -/
theorem sphere_curvePacking_of_disjoint_plane_representatives
    {A : Finset (OnePoint ℂ)} (hinf : OnePoint.infty ∈ A)
    {n : ℕ} (γ : Fin n → CurveRep A) (c : Fin n → C(Circle, ℂ))
    (hc : ∀ i t, (c i t : OnePoint ℂ) = ((γ i).loop t : OnePoint ℂ))
    (hdisj : ∀ i j, i ≠ j → Disjoint (range (c i)) (range (c j)))
    (hsets : Injective (fun i => enclosedMarksOfPlaneLoop A (c i))) :
    n ≤ A.card - 3 := by
  classical
  by_cases hn : n = 0
  · simp [hn]
  let M := A.erase OnePoint.infty
  let B (i : Fin n) := enclosedMarksOfPlaneLoop A (c i)
  let F : Finset (Finset (OnePoint ℂ)) := Finset.univ.image B
  have hJ (i : Fin n) : IsJordanCurve (range (c i)) := by
    refine isJordanCurve_range (c i).continuous fun s t hst => (γ i).simple (Subtype.ext ?_)
    rw [← hc, ← hc, hst]
  have hB (i : Fin n) : 2 ≤ (B i).card := (two_le_card_marks_each_side_of_planar_essential
    (γ i) (c i) (hc i)).1
  have hSub (i : Fin n) : B i ⊆ M := by
    intro x hx
    obtain ⟨hxA, ⟨z, -, hxz⟩⟩ := Finset.mem_filter.1 hx
    exact Finset.mem_erase.2 ⟨hxz ▸ OnePoint.coe_ne_infty z, hxA⟩
  have hProper (i : Fin n) : B i ⊂ M := by
    refine Finset.ssubset_iff_subset_ne.2 ⟨hSub i, ?_⟩
    intro heq
    let O := A.filter fun x => x ∈ (OnePoint.some '' (filledHull (range (c i)) \ range (c i)))ᶜ
    have hO : 1 < O.card := (two_le_card_marks_each_side_of_planar_essential (γ i) (c i) (hc i)).2
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 hO
    have hNot (w : OnePoint ℂ) (hw : w ∈ O) (hwi : w ≠ OnePoint.infty) : False := by
      obtain ⟨hwA, hwO⟩ := Finset.mem_filter.1 hw
      have hwB : w ∈ B i := heq ▸ Finset.mem_erase.2 ⟨hwi, hwA⟩
      obtain ⟨-, z, hzh, rfl⟩ := Finset.mem_filter.1 hwB
      have hzc : z ∈ range (c i) := by
        by_contra hz
        exact hwO ⟨z, ⟨hzh, hz⟩, rfl⟩
      obtain ⟨t, rfl⟩ := hzc
      exact ((γ i).loop t).2 ((hc i t) ▸ hwA)
    by_cases hxI : x = OnePoint.infty
    · exact hNot y hy (fun hyI => hxy (hxI.trans hyI.symm))
    · exact hNot x hx hxI
  have hLam (i j : Fin n) : B i ⊆ B j ∨ B j ⊆ B i ∨ Disjoint (B i) (B j) := by
    have hMono (k l : Fin n) (h : filledHull (range (c k)) ⊆ filledHull (range (c l))) :
        B k ⊆ B l := by
      intro w hw
      obtain ⟨hwA, hwB⟩ := Finset.mem_filter.1 hw
      exact Finset.mem_filter.2 ⟨hwA, image_mono h hwB⟩
    by_cases hij : i = j
    · exact Or.inl (hij ▸ Finset.Subset.refl _)
    by_cases hD : Disjoint (filledHull (range (c i))) (filledHull (range (c j)))
    · refine Or.inr (Or.inr (Finset.disjoint_left.2 fun w hwi hwj => ?_))
      obtain ⟨-, x, hx, rfl⟩ := Finset.mem_filter.1 hwi
      obtain ⟨-, y, hy, hyx⟩ := Finset.mem_filter.1 hwj
      exact Set.disjoint_left.1 hD hx ((OnePoint.coe_injective hyx) ▸ hy)
    · obtain ⟨x, hxi, hxj⟩ := not_disjoint_iff.1 hD
      rcases filledHull_comparable (hJ i) (hJ j) (hdisj i j hij) hxi hxj with hs | hs
      · exact Or.inl (hMono i j hs)
      · exact Or.inr (Or.inl (hMono j i hs))
  have hM : 2 ≤ M.card := (hB ⟨0, Nat.pos_of_ne_zero hn⟩).trans
    (Finset.card_le_card (hSub ⟨0, Nat.pos_of_ne_zero hn⟩))
  have hCount := laminar_family_card_add_two_le M F hM
    (by rintro U hU; obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hU; exact hProper i)
    (by rintro U hU; obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hU; exact hB i)
    (by
      rintro U hU V hV
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hU
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hV
      exact hLam i j)
  rw [show F = Finset.univ.image B from rfl, Finset.card_image_of_injective _ hsets,
    Finset.card_univ, Fintype.card_fin, show M = A.erase OnePoint.infty from rfl,
    Finset.card_erase_of_mem hinf] at hCount
  omega

end Thurston
