module

public import Thurston.Levy.NormalizedRoundBoundaryWindings

@[expose] public section

/-! # Round argument principle with a divisor on the target surface -/

open Set Metric Function Topology
open scoped BigOperators

noncomputable section

namespace Thurston

open scoped Classical

/-- A round coordinate with no divisor point on its circle gives a
normalized coefficient and tangent winding. The sum is taken on the
target surface in which the divisor is given. -/
theorem exists_round_windings_of_coordinate_divisor
    {X : Type*} [TopologicalSpace X] [T1Space X]
    {f : ℂ → ℂ} {e : ℂ → X} {U : Set ℂ} (hU : IsOpen U)
    (he : ContinuousOn e U) (hInj : InjOn e U)
    (hf : MeromorphicOn f U) (D : X →₀ ℤ)
    (hOrder : ∀ z ∈ U, meromorphicOrderAt f z = (D (e z) : WithTop ℤ))
    {r : ℝ} (hr : 0 < r) (hClosed : closedBall 0 r ⊆ U)
    (hNoDiv : ∀ z ∈ sphere 0 r, D (e z) = 0) :
    ∃ V : Set ℂ, IsOpen V ∧ closedBall 0 r ⊆ V ∧ V ⊆ U ∧
      ∃ u v : C(Circle, {z : ℂ // z ≠ 0}),
        nonzeroLoopDegree u = (∑ x ∈ D.support.filter (fun x => x ∈ e '' ball 0 r), D x) ∧
        nonzeroLoopDegree v = 2 + (∑ x ∈ D.support.filter (fun x => x ∈ e '' ball 0 r), D x) ∧
        (∀ t : Circle, (u t : ℂ) = toMeromorphicNFOn f V ((r : ℂ) * (t : ℂ))) ∧
        ∀ t : Circle, (v t : ℂ) = (u t : ℂ) * (Complex.I * ((r : ℂ) * (t : ℂ))) ^ 2 := by
  let bad := D.support.filter (fun x => x ∉ e '' ball 0 r)
  let V := U ∩ e ⁻¹' (bad : Set X)ᶜ
  have hV : IsOpen V := he.isOpen_inter_preimage hU bad.finite_toSet.isClosed.isOpen_compl
  have hV' : closedBall 0 r ⊆ V := by
    intro z hz
    refine ⟨hClosed hz, ?_⟩
    change e z ∉ bad
    intro h
    have hB : e z ∉ e '' ball 0 r := (Finset.mem_filter.1 h).2
    have hz' : z ∈ sphere 0 r := by
      rw [← closedBall_sdiff_ball]
      exact ⟨hz, fun hz => hB (mem_image_of_mem _ hz)⟩
    exact (Finsupp.mem_support_iff.1 (Finset.mem_filter.1 h).1) (hNoDiv z hz')
  have hB : ball (0 : ℂ) r ⊆ V := ball_subset_closedBall.trans hV'
  let P₀ := ball (0 : ℂ) r ∩ e ⁻¹' (D.support : Set X)
  have hP₀ : P₀.Finite := by
    have hh : (e '' P₀).Finite := D.support.finite_toSet.subset (by
      rintro _ ⟨z, hz, rfl⟩
      exact hz.2)
    exact hh.of_finite_image (hInj.mono (inter_subset_left.trans (hB.trans inter_subset_left)))
  let P := hP₀.toFinset
  have hP : ∀ z : ℂ, z ∈ P ↔ z ∈ ball 0 r ∧ e z ∈ D.support :=
    fun z => hP₀.mem_toFinset
  have hOff : ∀ z ∈ V, z ∉ P → meromorphicOrderAt f z = 0 := by
    intro z hz hzP
    rw [hOrder z hz.1]
    by_contra! h
    have hM : e z ∈ D.support := Finsupp.mem_support_iff.2 (by simpa using h)
    have hzImg : e z ∈ e '' ball 0 r := by
      by_contra h
      exact hz.2 (Finset.mem_filter.2 ⟨hM, h⟩)
    obtain ⟨w, hw, heq⟩ := hzImg
    exact hzP ((hP z).2 ⟨hInj (hB hw).1 hz.1 heq ▸ hw, hM⟩)
  have hSum : (∑ z ∈ P, D (e z)) =
      ∑ x ∈ D.support.filter (fun x => x ∈ e '' ball 0 r), D x := by
    apply Finset.sum_bij (fun z _ => e z)
    · intro z hz
      exact Finset.mem_filter.2 ⟨(hP z).1 hz |>.2, mem_image_of_mem _ ((hP z).1 hz).1⟩
    · intro z hz w hw heq
      exact hInj (hB ((hP z).1 hz).1).1 (hB ((hP w).1 hw).1).1 heq
    · intro x hx
      obtain ⟨z, hz, rfl⟩ := (Finset.mem_filter.1 hx).2
      exact ⟨z, (hP z).2 ⟨hz, (Finset.mem_filter.1 hx).1⟩, rfl⟩
    · intro z hz
      rfl
  obtain ⟨u, v, hu, hv, huVal, hvVal⟩ := exists_normalized_round_boundary_windings
    hV (fun z hz => hf z hz.1) hr hV' P (D ∘ e)
    (fun z hz => ((hP z).1 hz).1) hOff
    (fun z hz => hOrder z ((hB ((hP z).1 hz).1).1))
  simp only [Function.comp_apply] at hu hv
  rw [hSum] at hu hv
  exact ⟨V, hV, hV', inter_subset_left, u, v, hu, hv, huVal,
    fun t => by simpa only [mul_assoc] using hvVal t⟩

end Thurston
