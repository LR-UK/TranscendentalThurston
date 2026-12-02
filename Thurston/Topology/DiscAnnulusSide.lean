module

public import Thurston.Topology.EmbeddedDiscInterior
public import Thurston.Topology.AnnulusSides

@[expose] public section

/-! # An exterior half of a collar around an embedded disk -/

open Set Metric LiZhongQC

namespace Thurston

/-- One radial side of a collar of the disk boundary is disjoint from
the open disk. The disk may be on either side in the given coordinates. -/
theorem disjoint_disk_of_one_annulus_side
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    {F f : ℂ → X} {a r b : ℝ} (ha : 0 < a) (har : a < r) (hrb : r < b)
    (hF : Continuous F) (hi : InjOn F (closedBall 0 1))
    (hf : ContinuousOn f (annulus a b)) (hfi : InjOn f (annulus a b))
    (hb : F '' sphere 0 1 = f '' sphere 0 r) :
    Disjoint (f '' annulus a r) (F '' ball 0 1) ∨
      Disjoint (f '' annulus r b) (F '' ball 0 1) := by
  have hmid : sphere (0 : ℂ) r ⊆ annulus a b := fun z hz => by
    have hz' := mem_sphere_zero_iff_norm.mp hz
    exact ⟨hz' ▸ har, hz' ▸ hrb⟩
  have hlow : annulus a r ⊆ annulus a b := fun _ hz => ⟨hz.1, hz.2.trans hrb⟩
  have hhigh : annulus r b ⊆ annulus a b := fun _ hz => ⟨har.trans hz.1, hz.2⟩
  have hMiss {V : Set ℂ} (hV : V ⊆ annulus a b) (hn : ∀ z ∈ V, ‖z‖ ≠ r) :
      f '' V ⊆ (F '' sphere 0 1)ᶜ := by
    rw [hb]
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, he⟩
    exact hn z hz ((hfi (hmid hw) (hV hz) he) ▸ mem_sphere_zero_iff_norm.mp hw)
  have hInt := interior_image_closedUnitDisc hF hi
  have hDisc : IsOpen (F '' ball 0 1) := hInt ▸ isOpen_interior
  have hInside {V : Set ℂ} (hV : V ⊆ annulus a b) (hConn : IsPreconnected V)
      (hn : ∀ z ∈ V, ‖z‖ ≠ r) (hnD : ¬ Disjoint (f '' V) (F '' ball 0 1)) :
      f '' V ⊆ F '' ball 0 1 := by
    obtain ⟨x, hxV, hxD⟩ := Set.not_disjoint_iff.mp hnD
    rw [← connectedComponentIn_compl_disc_boundary hF hi hDisc hxD]
    exact (hConn.image f (hf.mono hV)).subset_connectedComponentIn hxV (hMiss hV hn)
  by_contra! hh
  have hPre (s t : ℝ) (hs : 0 < s) (hst : s < t) : IsPreconnected (annulus s t) := by
    simpa only [image_id] using isPreconnected_annulus_image hs hst (f := id) continuousOn_id
  have hL := hInside hlow (hPre a r ha har)
    (fun z hz => ne_of_lt hz.2) hh.1
  have hR := hInside hhigh (hPre r b (ha.trans har) hrb)
    (fun z hz => ne_of_gt hz.1) hh.2
  have hC : f '' annulus a b ⊆ F '' closedBall 0 1 := by
    rintro _ ⟨z, hz, rfl⟩
    rcases lt_trichotomy ‖z‖ r with hl | hm | hr
    · exact image_mono ball_subset_closedBall (hL ⟨z, ⟨hz.1, hl⟩, rfl⟩)
    · apply image_mono sphere_subset_closedBall
      rw [hb]
      exact ⟨z, mem_sphere_zero_iff_norm.mpr hm, rfl⟩
    · exact image_mono ball_subset_closedBall (hR ⟨z, ⟨hr, hz.2⟩, rfl⟩)
  have hO : IsOpen (f '' annulus a b) :=
    (isOpen_annulus a b).image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ) hf hfi rfl
  have hz : (r : ℂ) ∈ sphere (0 : ℂ) r := by
    simp [abs_of_pos (ha.trans har)]
  have hZ : f (r : ℂ) ∈ F '' ball (0 : ℂ) 1 := hInt ▸
    interior_maximal hC hO (mem_image_of_mem _ (hmid hz))
  have hB : f (r : ℂ) ∈ F '' sphere (0 : ℂ) 1 := hb ▸ mem_image_of_mem _ hz
  rw [image_ball_eq_image_closedBall_sdiff_image_sphere hi] at hZ
  exact hZ.2 hB

end Thurston

