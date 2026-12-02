module

public import Thurston.Topology.PuncturedDiscEmbeddingLimit
public import Thurston.Levy.PuncturedDifferentialExtension
public import Thurston.Levy.FinitePuncturedCover

@[expose] public section

/-! # A punctured disc embedded in a compact surface fills to an embedded disc -/

open Set Function Filter Metric Topology TauCeti
open scoped Manifold ContDiff
noncomputable section

namespace Thurston

/-- Extend an embedding of a holomorphic punctured disc into a compact
surface across the origin. The new value is outside the old image. -/
theorem exists_filled_disc_embedding
    {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    (F : unitDiscPuncturedOpen → X) (hInj : Injective F)
    (hHol : ∀ z, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F z) :
    ∃ E : ℂ → X, (∀ z : unitDiscPuncturedOpen, E z = F z) ∧
      ContinuousOn E (ball 0 1) ∧ InjOn E (ball 0 1) := by
  classical
  let U := ball (0 : ℂ) 1 \ {0}
  let J := openInclusionInverse unitDiscPuncturedOpen puncturedDiscBasepoint
  let f := F ∘ J
  have hU : IsOpen U := isOpen_ball.sdiff isClosed_singleton
  have hJ (z : ℂ) (hz : z ∈ U) : J z = (⟨z, hz⟩ : unitDiscPuncturedOpen) := by
    apply Subtype.ext
    change (openInclusionInverse unitDiscPuncturedOpen puncturedDiscBasepoint z : ℂ) = z
    exact openInclusionInverse_val puncturedDiscBasepoint (show z ∈ unitDiscPuncturedOpen from hz)
  have hf (z : ℂ) (hz : z ∈ U) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f z := by
    have hJhol : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) J z :=
      openInclusionInverse_holomorphic (U := unitDiscPuncturedOpen)
        puncturedDiscBasepoint (show z ∈ unitDiscPuncturedOpen from hz)
    exact (hHol (J z)).comp z hJhol
  have hi : InjOn f U := by
    intro z hz w hw he
    have h := hInj he
    rw [hJ z hz, hJ w hw] at h
    exact congrArg Subtype.val h
  have hC : ContinuousOn f U := fun z hz => (hf z hz).continuousAt.continuousWithinAt
  obtain ⟨p, hp⟩ := exists_limit_of_injective_punctured_disc hf hi
  have hExcl : p ∉ f '' U := by
    rintro ⟨z, hz, he⟩
    have hz₀ : z ≠ 0 := hz.2
    let r := ‖z‖ / 2
    have hr : 0 < r := half_pos (norm_pos_iff.2 hz₀)
    let W := U \ closedBall (0 : ℂ) r
    have hW : IsOpen W := hU.sdiff isClosed_closedBall
    have hzW : z ∈ W := by
      refine ⟨hz, ?_⟩
      simp only [Metric.mem_closedBall, dist_zero_right, not_le, r]
      exact half_lt_self (norm_pos_iff.2 hz₀)
    have hpW : p ∈ f '' W := ⟨z, hzW, he⟩
    have hOpen : IsOpen (f '' W) :=
      isOpen_image_of_continuousOn_injOn_surface hW (hC.mono sdiff_subset) (hi.mono sdiff_subset)
    have hev : ∀ᶠ w in 𝓝[≠] (0 : ℂ), w ∈ U ∧ w ∈ ball (0 : ℂ) r ∧ f w ∈ f '' W := by
      have hUev : ∀ᶠ w in 𝓝[≠] (0 : ℂ), w ∈ U :=
        inter_mem (nhdsWithin_le_nhds (ball_mem_nhds 0 one_pos)) self_mem_nhdsWithin
      have hrev : ∀ᶠ w in 𝓝[≠] (0 : ℂ), w ∈ ball (0 : ℂ) r :=
        nhdsWithin_le_nhds (ball_mem_nhds 0 hr)
      exact hUev.and (hrev.and (hp.eventually (hOpen.mem_nhds hpW)))
    obtain ⟨w, hw, hwr, y, hy, hwy⟩ := hev.exists
    have hEq := hi hy.1 hw hwy
    exact hy.2 (hEq.symm ▸ ball_subset_closedBall hwr)
  let E := Function.update f 0 p
  have hE (z : ℂ) (hz : z ≠ 0) : E z = f z := Function.update_of_ne hz _ _
  refine ⟨E, fun z => ?_, ?_, ?_⟩
  · rw [hE z z.2.2]
    change F (J z) = F z
    rw [hJ z z.2]
  · intro z hz
    rcases eq_or_ne z 0 with rfl | hn
    · exact (continuousAt_update_same.2 hp).continuousWithinAt
    · have hPN : ∀ᶠ w in 𝓝 z, w ≠ 0 := isOpen_compl_singleton.mem_nhds hn
      have hNear : E =ᶠ[𝓝 z] f := hPN.mono fun w hw => hE w hw
      exact ((hf z ⟨hz, hn⟩).continuousAt.congr_of_eventuallyEq hNear).continuousWithinAt
  · intro z hz w hw he
    rcases eq_or_ne z 0 with rfl | hzne
    · by_contra! hn
      apply hExcl
      refine ⟨w, ⟨hw, Ne.symm hn⟩, ?_⟩
      rw [← hE w (Ne.symm hn), ← he]
      exact Function.update_self _ _ _
    · rcases eq_or_ne w 0 with rfl | hwne
      · exfalso
        apply hExcl
        refine ⟨z, ⟨hz, hzne⟩, ?_⟩
        rw [← hE z hzne, he]
        exact Function.update_self _ _ _
      · exact hi ⟨hz, hzne⟩ ⟨hw, hwne⟩ ((hE z hzne).symm.trans (he.trans (hE w hwne)))

end Thurston