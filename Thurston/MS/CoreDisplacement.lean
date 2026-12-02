module

public import Thurston.MS.HoloDiscCover

@[expose] public section

/-! # Bounded displacement over a compact core

Let `π` be a holomorphic disc covering of `X ∖ A` (`IsHoloDiscCover A π`) and let `F` be
continuous on the disc, with values in the disc, commuting with every disc automorphism `γ` that
satisfies `π ∘ γ = π` on the disc. Then for every compact `K ⊆ X ∖ A`, the displacement
`w ↦ hyperbolicDist w (F w)` is bounded on `π⁻¹ K ∩ Δ` (`exists_hyperbolicDist_le_of_isCompact`).

The displacement is invariant under deck transformations, which act transitively on fibres
(`IsHoloDiscCover.exists_deck`) by hyperbolic isometries. Near each point of `K` it is bounded
through a holomorphic local section, and finitely many such neighbourhoods cover `K`.
-/

open Set Metric Filter Topology Complex
open scoped Manifold

namespace Thurston.MS

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {A : Set X} {π : ℂ → X}

/-- **Bounded displacement over a compact core.** -/
theorem exists_hyperbolicDist_le_of_isCompact (hπ : IsHoloDiscCover A π) {F : ℂ → ℂ}
    (hFc : ContinuousOn F (ball 0 1)) (hFΔ : ∀ w : ℂ, ‖w‖ < 1 → ‖F w‖ < 1)
    (hFdeck : ∀ γ : ℂ → ℂ, IsDiskAutPlus γ → (∀ w : ℂ, ‖w‖ < 1 → π (γ w) = π w) →
      ∀ w : ℂ, ‖w‖ < 1 → F (γ w) = γ (F w))
    {K : Set X} (hK : IsCompact K) (hKA : ∀ y ∈ K, y ∉ A) :
    ∃ C : ℝ, ∀ w : ℂ, ‖w‖ < 1 → π w ∈ K → TauCeti.hyperbolicDist w (F w) ≤ C := by
  set d : ℂ → ℝ := fun w => TauCeti.hyperbolicDist w (F w) with hd
  -- invariance on fibres
  have hinv : ∀ w w' : ℂ, ‖w‖ < 1 → ‖w'‖ < 1 → π w = π w' → d w = d w' := by
    intro w w' hw hw' h
    obtain ⟨γ, hγ, hγw, hγπ⟩ := hπ.exists_deck hw' hw h.symm
    simp only [hd]
    rw [← hγw, hFdeck γ hγ hγπ w' hw', hyperbolicDist_diskAutPlus hγ hw' (hFΔ w' hw')]
  -- local bounds
  have hloc : ∀ y ∈ K, ∃ O ∈ 𝓝 y, ∃ C : ℝ, ∀ w : ℂ, ‖w‖ < 1 → π w ∈ O → d w ≤ C := by
    intro y hy
    obtain ⟨w₀, hw₀, rfl⟩ := hπ.surj y (hKA y hy)
    obtain ⟨s, hs, hsec, hsπ⟩ := hπ.localInv w₀ hw₀
    have hsw₀ : s (π w₀) = w₀ := hsπ.self_of_nhds
    have hdc : ContinuousAt d w₀ := by
      have hF : ContinuousAt F w₀ := hFc.continuousAt (isOpen_ball.mem_nhds
        (mem_ball_zero_iff.2 hw₀))
      exact ContinuousAt.comp (f := fun w : ℂ => (w, F w))
        (continuousAt_hyperbolicDist hw₀ (hFΔ w₀ hw₀)) (continuousAt_id.prodMk hF)
    have hds : ContinuousAt (fun y' => d (s y')) (π w₀) :=
      ContinuousAt.comp_of_eq hdc hs.continuousAt hsw₀
    have hev : ∀ᶠ y' in 𝓝 (π w₀), d (s y') < d w₀ + 1 := by
      have hlt : d (s (π w₀)) < d w₀ + 1 := by rw [hsw₀]; linarith
      exact hds.eventually (gt_mem_nhds hlt)
    refine ⟨_, hsec.and hev, d w₀ + 1, fun w hw hwO => ?_⟩
    obtain ⟨⟨h1, h2⟩, h3⟩ := hwO
    rw [hinv w (s (π w)) hw h1 h2.symm]
    exact h3.le
  choose O hO C hC using hloc
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' O hO
  refine ⟨∑ x ∈ t, |C x x.2|, fun w hw hwK => ?_⟩
  obtain ⟨x, hxt, hx⟩ := mem_iUnion₂.1 (ht hwK)
  calc d w ≤ C x x.2 := hC x x.2 w hw hx
    _ ≤ |C x x.2| := le_abs_self _
    _ ≤ ∑ x ∈ t, |C x x.2| :=
      Finset.single_le_sum (f := fun x : K => |C x x.2|) (fun _ _ => abs_nonneg _) hxt

end Thurston.MS
