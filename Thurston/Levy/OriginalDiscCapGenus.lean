module

public import Thurston.Levy.CappedDiscGenus
public import Thurston.Levy.AnalyticRoundCoordinate

@[expose] public section

/-! # Genus of the capping of a disc with one analytic collar -/

open Set Function Metric Topology TauCeti
open scoped ContDiff Manifold

noncomputable section

namespace Thurston

/-- A topological disc with its whole boundary glued to a round cap has
analytic genus zero. The input identities are those of the reciprocal
cut at the original boundary. -/
theorem analytic_genus_zero_of_original_disc_cap
    {X V Y : Type*} [TopologicalSpace X] [TopologicalSpace V] [TopologicalSpace Y]
    [T2Space Y] [CompactSpace Y] [ConnectedSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    {B : Set X} {src : V → X} {core : V → Y} {pre : X → V}
    (hCore : IsOpenEmbedding core) (hPre : LeftInverse pre src)
    (hSrc : closure B ⊆ range src)
    (hPreC : ∀ x ∈ closure B, ContinuousAt pre x)
    {e : PartialDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ℂ Y ω} {r : ℝ} (hr : 0 < r)
    (he : closedBall 0 r ⊆ e.source)
    (d : ℂ → X) (hd : ContinuousOn d (closedBall 0 1)) (hdi : InjOn d (closedBall 0 1))
    (hdB : d '' closedBall 0 1 = closure B)
    (hL : core '' (src ⁻¹' closure B) = (e '' ball 0 r)ᶜ)
    (hFront : e '' sphere 0 r = core '' (src ⁻¹' (d '' sphere 0 1))) :
    genus Y = 0 := by
  let b (z : ℂ) := (r : ℂ) * z
  have hbi : Injective b := fun _ _ h => mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') h
  have hbC : Continuous b := continuous_const.mul continuous_id
  have hbₙ (z : ℂ) : ‖b z‖ = r * ‖z‖ := by
    rw [show b z = (r : ℂ) * z from rfl, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have hbSurj : Surjective b := by
    intro z
    refine ⟨z / (r : ℂ), ?_⟩
    change (r : ℂ) * (z / (r : ℂ)) = z
    field_simp [Complex.ofReal_ne_zero.2 hr.ne']
  have hbBall : b '' closedBall 0 1 = closedBall 0 r := by
    have hB : b ⁻¹' closedBall 0 r = closedBall (0 : ℂ) 1 := by
      ext z
      rw [mem_preimage, mem_closedBall_zero_iff, mem_closedBall_zero_iff, hbₙ]
      constructor
      · intro h
        exact le_of_not_gt fun hz => (not_lt_of_ge h) (by
          simpa using mul_lt_mul_of_pos_left hz hr)
      · intro hz
        simpa using mul_le_mul_of_nonneg_left hz hr.le
    rw [← hB, image_preimage_eq_of_subset (fun z _ => hbSurj z)]
  have hbSphere : b '' sphere 0 1 = sphere 0 r := by
    have hS : b ⁻¹' sphere 0 r = sphere (0 : ℂ) 1 := by
      ext z
      rw [mem_preimage, mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm, hbₙ]
      simpa using (mul_right_inj' hr.ne' : r * ‖z‖ = r * 1 ↔ ‖z‖ = 1)
    rw [← hS, image_preimage_eq_of_subset (fun z _ => hbSurj z)]
  let κ := e ∘ b
  have hK : κ '' closedBall 0 1 = e '' closedBall 0 r := by rw [image_comp, hbBall]
  have hK' : κ '' sphere 0 1 = e '' sphere 0 r := by rw [image_comp, hbSphere]
  let L := core '' (src ⁻¹' closure B)
  let f := core ∘ pre ∘ d
  have hPreRight {x : X} (hx : x ∈ closure B) : src (pre x) = x := by
    obtain ⟨v, rfl⟩ := hSrc hx
    rw [hPre v]
  have hFd : ContinuousOn f (closedBall 0 1) := by
    intro z hz
    have hz' : d z ∈ closure B := hdB ▸ mem_image_of_mem d hz
    exact hCore.continuous.continuousAt.comp_continuousWithinAt
      ((hPreC _ hz').comp_continuousWithinAt (hd _ hz))
  have hFi : InjOn f (closedBall 0 1) := by
    intro x hx y hy h
    have hx' : d x ∈ closure B := hdB ▸ mem_image_of_mem d hx
    have hy' : d y ∈ closure B := hdB ▸ mem_image_of_mem d hy
    have hEq := congrArg src (hCore.injective h)
    change src (pre (d x)) = src (pre (d y)) at hEq
    rw [hPreRight hx', hPreRight hy'] at hEq
    exact hdi hx hy hEq
  have hEmbImg (S : Set ℂ) (hS : S ⊆ closedBall 0 1) :
      f '' S = core '' (src ⁻¹' (d '' S)) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨pre (d z), ⟨z, hz, ?_⟩, rfl⟩
      exact (hPreRight (hdB ▸ mem_image_of_mem _ (hS hz))).symm
    · rintro ⟨v, ⟨z, hz, he⟩, rfl⟩
      exact ⟨z, hz, congrArg core ((congrArg pre he).trans (hPre v))⟩
  have hFB : f '' closedBall 0 1 = L := by rw [hEmbImg _ (Subset.rfl), hdB]
  have hFS : f '' sphere 0 1 = e '' sphere 0 r := by
    rw [hEmbImg _ sphere_subset_closedBall, ← hFront]
  have heI := e.toPartialEquiv.injOn.mono he
  have hEq : L ∩ (e '' closedBall 0 r) = e '' sphere 0 r := by
    change (core '' (src ⁻¹' closure B)) ∩ (e '' closedBall 0 r) = _
    rw [hL, inter_comm, ← Set.sdiff_eq, ← heI.image_sdiff_subset ball_subset_closedBall,
      closedBall_sdiff_ball]
  let F : ClosedDiscFilling Unit Y L :=
    { chart := fun _ => κ
      continuous := fun _ => (e.contMDiffOn_toFun.continuousOn.mono he).comp hbC.continuousOn
        (fun z hz => hbBall ▸ mem_image_of_mem _ hz)
      injective_disc := fun _ => heI.comp hbi.injOn
        (fun z hz => hbBall ▸ mem_image_of_mem _ hz)
      core_closed := (hFB ▸ (isCompact_closedBall _ _).image_of_continuousOn hFd).isClosed
      disjoint_discs := fun _ _ h => (h (Subsingleton.elim _ _)).elim
      overlap := fun _ => by rw [hK, hK']; exact hEq
      cover := by
        apply eq_univ_of_forall
        intro y
        by_cases hy : y ∈ e '' ball 0 r
        · exact Or.inr (mem_iUnion.2 ⟨(), hK.symm ▸ image_mono ball_subset_closedBall hy⟩)
        · apply Or.inl
          change y ∈ core '' (src ⁻¹' closure B)
          rw [hL]
          exact hy }
  apply analytic_genus_zero_of_hasGenus_zero
  exact hasGenus_zero_of_capping_disc F f hFd hFi hFB (hFS.trans hK'.symm)

end Thurston
