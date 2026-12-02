module

public import Thurston.Levy.RationalInverseCapBoundary

@[expose] public section

/-! # The complementary region of an actual inverse cap -/

open Set Filter Function Metric Topology TauCeti

noncomputable section
namespace Thurston

/-- An actual inverse chart is open at an unramified centre and on
the whole punctured disc. The inverse of the smaller round disc has
the expected frontier in the original marked sphere. -/
theorem inverseDisc_open_and_frontier_of_unramifiedAlong
    {S : Type*} [TopologicalSpace S] [T2Space S] {A : Finset S}
    (D : CentredMarkedCap A) {f : S → S} {m : ℕ} {e : S → ℕ}
    (hlocal : ∀ y, IsLocalPowerAt f y (e y))
    (hCov : IsCoveringMapOn (f^[m]) ((A : Set S)ᶜ))
    (g : C(↥(ball (0 : ℂ) D.radius), S))
    (hg : ∀ z, f^[m] (g z) = D.chart.symm z)
    (hu : UnramifiedAlong f e m (g ⟨0, mem_ball_self (zero_lt_one.trans D.one_lt_radius)⟩)) :
    IsOpen (D.inverseDisc g) ∧
      frontier (D.inverseDisc g) =
        {x | ∃ z : ball (0 : ℂ) D.radius, (z : ℂ) ∈ sphere (0 : ℂ) 1 ∧ g z = x} := by
  classical
  let R := ball (0 : ℂ) D.radius
  let z₀ : R := ⟨0, mem_ball_self (zero_lt_one.trans D.one_lt_radius)⟩
  let G (z : ℂ) : S := if hz : z ∈ R then g ⟨z, hz⟩ else g z₀
  have he (z : ℂ) (hz : z ∈ R) : G z = g ⟨z, hz⟩ := dite_eq_left hz
  have hc : ContinuousOn G R := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact g.continuous.congr (fun z => (he z z.2).symm)
  have hMap : EqOn (f^[m] ∘ G) D.chart.symm R := fun z hz => by
    change f^[m] (G z) = D.chart.symm z
    rw [he z hz, hg]
  have hComp : IsLocalHomeomorphOn (f^[m] ∘ G) R := by
    have hChart : IsLocalHomeomorphOn D.chart.symm R :=
      fun _ hz => ⟨D.chart.symm, D.ball_subset_target hz, rfl⟩
    apply hChart.congr_of_eventuallyEq
    intro z hz
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw using (hMap hw).symm
  have hF : IsLocalHomeomorphOn (f^[m]) (G '' R) := by
    apply IsLocalHomeomorphOn.mk
    rintro y ⟨z, hz, rfl⟩
    by_cases h : z = 0
    · subst z
      rw [he 0 hz]
      exact exists_openPartialHomeomorph_of_unramifiedAlong hlocal hu
    · have hMark : f^[m] (G z) ∈ (A : Set S)ᶜ := by
        rw [show f^[m] (G z) = D.chart.symm z from hMap hz]
        exact D.marked_subset_centre ⟨z, ⟨hz, h⟩, rfl⟩
      obtain ⟨E, hzE, hE⟩ := hCov.isLocalHomeomorphOn (G z) hMark
      exact ⟨E, hzE, fun _ _ => congrFun hE _⟩
  have hG : IsLocalHomeomorphOn G R :=
    hComp.of_comp_left hF (fun z hz => hc.continuousAt (isOpen_ball.mem_nhds hz))
  have hC : closedBall (0 : ℂ) 1 ⊆ R := closedBall_subset_ball D.one_lt_radius
  have hI : InjOn G (closedBall (0 : ℂ) 1) := by
    intro z hz w hw hij
    apply D.chart.symm.injOn (D.ball_subset_target (hC hz)) (D.ball_subset_target (hC hw))
    rw [← hMap (hC hz), ← hMap (hC hw), Function.comp_apply, Function.comp_apply, hij]
  have hDisc : D.inverseDisc g = G '' ball (0 : ℂ) 1 := by
    ext x
    constructor
    · rintro ⟨z, hz, hx⟩
      exact ⟨z, hz, (he z z.2).trans hx⟩
    · rintro ⟨z, hz, hx⟩
      exact ⟨⟨z, hC (ball_subset_closedBall hz)⟩, hz, (he z _).symm.trans hx⟩
  have ho : IsOpen (G '' ball (0 : ℂ) 1) :=
    (hG.mono (ball_subset_ball D.one_lt_radius.le)).isOpen_image isOpen_ball
  have hCl : closure (G '' ball (0 : ℂ) 1) = G '' closedBall (0 : ℂ) 1 := by
    apply subset_antisymm
    · exact closure_minimal (image_mono ball_subset_closedBall)
        ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn (hc.mono hC)).isClosed
    · have heq : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
      have hCont : ContinuousOn G (closure (ball (0 : ℂ) 1)) := hc.mono (heq.symm ▸ hC)
      simpa only [heq] using hCont.image_closure
  have hFr : frontier (G '' ball (0 : ℂ) 1) = G '' sphere (0 : ℂ) 1 := by
    rw [frontier, ho.interior_eq, hCl]
    have hSplit : G '' closedBall (0 : ℂ) 1 = G '' ball (0 : ℂ) 1 ∪ G '' sphere (0 : ℂ) 1 := by
      rw [← ball_union_sphere, image_union]
    have hDisj : Disjoint (G '' ball (0 : ℂ) 1) (G '' sphere (0 : ℂ) 1) := by
      apply disjoint_left.2
      rintro _ ⟨z, hz, e₁⟩ ⟨w, hw, e₂⟩
      have heq := hI (ball_subset_closedBall hz) (sphere_subset_closedBall hw) (e₁.trans e₂.symm)
      exact (mem_ball_zero_iff.1 hz).ne ((congrArg norm heq).trans (mem_sphere_zero_iff_norm.1 hw))
    rw [hSplit, Set.union_sdiff_cancel_left hDisj.inter_eq.subset]
  refine ⟨hDisc ▸ ho, ?_⟩
  rw [hDisc, hFr]
  ext x
  constructor
  · rintro ⟨z, hz, hx⟩
    have hzR := hC (sphere_subset_closedBall hz)
    exact ⟨⟨z, hzR⟩, hz, (he z hzR).symm.trans hx⟩
  · rintro ⟨z, hz, hx⟩
    exact ⟨z, hz, (he z z.2).trans hx⟩

/-- The inverse disc is the whole complementary component of the
upper core on its side of the lifted boundary. -/
theorem connectedComponentIn_eq_inverseDisc
    {S : Type*} [TopologicalSpace S] {A : Finset S} (D : CentredMarkedCap A)
    (g : C(↥(ball (0 : ℂ) D.radius), S)) {K : Set S}
    (hOpen : IsOpen (D.inverseDisc g)) (hOut : Disjoint (D.inverseDisc g) K)
    (hFront : frontier (D.inverseDisc g) ⊆ K)
    {x : S} (hx : x ∈ D.inverseDisc g) :
    connectedComponentIn Kᶜ x = D.inverseDisc g := by
  let R := ball (0 : ℂ) D.radius
  let U : Set R := Subtype.val ⁻¹' ball (0 : ℂ) 1
  have hU : IsPreconnected U := by
    apply IsEmbedding.subtypeVal.isInducing.isPreconnected_image.1
    have he : (Subtype.val : R → ℂ) '' U = ball (0 : ℂ) 1 := by
      rw [image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.2 (ball_subset_ball D.one_lt_radius.le)]
    rw [he]
    exact (convex_ball _ _).isPreconnected
  have hConn : IsPreconnected (D.inverseDisc g) := hU.image g g.continuous.continuousOn
  have hSub : D.inverseDisc g ⊆ Kᶜ := disjoint_left.1 hOut
  refine subset_antisymm ?_ (hConn.subset_connectedComponentIn hx hSub)
  apply isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hOpen
    ⟨x, mem_connectedComponentIn (hSub hx), hx⟩
  rintro y ⟨hy, hyK⟩
  by_contra hne
  have hf : y ∈ frontier (D.inverseDisc g) := by
    rw [frontier, hOpen.interior_eq]
    exact ⟨hy, hne⟩
  exact (connectedComponentIn_subset Kᶜ x hyK) (hFront hf)

end Thurston
