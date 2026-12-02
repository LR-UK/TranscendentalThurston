module

public import Thurston.Topology.PeripheralDisc

@[expose] public section

/-! # Essential marked circles bound discs with at least two marks -/

open Set Function Metric Topology
open scoped Classical

namespace Thurston

/-- If an embedded disc has a given essential nonperipheral class on
its boundary, its closed image contains at least two marks. -/
theorem two_le_card_marks_of_disc_boundary
    {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] {A : Finset S}
    (γ : CurveRep A) {Φ : ℂ → S} (hc : Continuous Φ) (hI : InjOn Φ (closedBall 0 1))
    (hb : Φ '' sphere 0 1 = range (fun t => (γ.loop t : S))) :
    2 ≤ (A.filter fun x => x ∈ Φ '' closedBall 0 1).card := by
  classical
  have ha (t : Circle) : ∃ z ∈ sphere (0 : ℂ) 1, Φ z = (γ.loop t : S) := by
    show (γ.loop t : S) ∈ Φ '' sphere 0 1
    rw [hb]
    exact mem_range_self t
  choose z hz hΦ using ha
  let F : ↥(sphere (0 : ℂ) 1) → S := fun w => Φ w
  let _ : CompactSpace ↥(sphere (0 : ℂ) 1) := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  have hF : IsEmbedding F := by
    have hF' : Continuous F := hc.comp continuous_subtype_val
    exact (hF'.isClosedEmbedding fun x y h =>
      Subtype.ext (hI (sphere_subset_closedBall x.2) (sphere_subset_closedBall y.2) h)).isEmbedding
  let z' (t : Circle) : ↥(sphere (0 : ℂ) 1) := ⟨z t, hz t⟩
  have hzc : Continuous z' := hF.isInducing.continuous_iff.2
    ((continuous_subtype_val.comp γ.loop.continuous).congr fun t => (hΦ t).symm)
  let a : C(Circle, ℂ) := ⟨z, continuous_subtype_val.comp hzc⟩
  by_contra! hcount
  have hOne : (A.filter fun x => x ∈ Φ '' closedBall 0 1).card ≤ 1 := by omega
  by_cases hmark : ∃ w ∈ closedBall (0 : ℂ) 1, Φ w ∈ A
  · obtain ⟨w, hw, hwA⟩ := hmark
    have hwi : ‖w‖ < 1 := by
      refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 hw) ?_
      intro he
      have hm : Φ w ∈ range (fun t => (γ.loop t : S)) := by
        rw [← hb]
        exact mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 he)
      obtain ⟨t, ht⟩ := hm
      apply (γ.loop t).2
      rw [show (γ.loop t : S) = Φ w from ht]
      exact hwA
    have honly : ∀ v ∈ closedBall (0 : ℂ) 1, Φ v ∈ A → Φ v = Φ w := by
      intro v hv hvA
      exact Finset.card_le_one_iff.1 hOne
        (Finset.mem_filter.2 ⟨hvA, mem_image_of_mem Φ hv⟩)
        (Finset.mem_filter.2 ⟨hwA, mem_image_of_mem Φ hw⟩)
    exact γ.nonperipheral ⟨Φ w, hwA, peripheral_of_disc γ.loop hc hI honly hwi rfl a hz hΦ⟩
  · exact not_essential_of_disc γ.loop hc
      (fun w hw hwA => hmark ⟨w, hw, hwA⟩) a hz hΦ γ.essential

end Thurston
