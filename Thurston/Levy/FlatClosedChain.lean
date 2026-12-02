module

public import Thurston.Levy.FlatBigon
public import LiZhongQC.Lemmas.FluxRoute

@[expose] public section

/-! # Excluding regular flat monogons and bigons on the uniformizing disc -/

open Set Complex LiZhongQC

namespace Thurston

/-- The orientation of a simple closed chain can be chosen after the
arcs have been supplied. The resulting flat polygon has at least three sides. -/
theorem three_le_sides_of_flat_chain {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ unitDisc) (hne : ∃ z ∈ unitDisc, φ z ≠ 0)
    {n : ℕ} [NeZero n] {side : Fin n → ℝ → ℂ} (hSide : fx_IsChain φ side) :
    3 ≤ n := by
  obtain ⟨P, -⟩ := fx_chain_polygon hSide
  exact three_le_sides_of_flat_polygon hφ hne P

/-- A regular closed leaf with its periodic tangent cannot be a simple
closed curve in the disc. The one-side polygon has angle π at the
artificial corner. -/
theorem no_closed_regular_phi_straight_arc {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ unitDisc) (c : ℝ → ℂ)
    (hStraight : IsPhiStraightArc φ c 0 1) (hSmooth : ContDiffOn ℝ 1 c (Icc 0 1))
    (hMem : c '' Icc 0 1 ⊆ unitDisc) (hClose : c 1 = c 0) (hSimple : InjOn c (Ico 0 1))
    (hTan : derivWithin c (Icc 0 1) 0 ≠ 0)
    (hPeriodicTan : derivWithin c (Icc 0 1) 1 = derivWithin c (Icc 0 1) 0) :
    False := by
  let side : Fin 1 → ℝ → ℂ := fun _ => c
  have hSide : fx_IsChain φ side := by
    refine ⟨fun _ => hStraight, fun _ => hSmooth, fun _ => hMem, fun _ => hClose,
      fun i j s hs t ht he => ⟨Subsingleton.elim i j, hSimple hs ht he⟩,
      fun _ => hTan, fun _ => hPeriodicTan.symm ▸ hTan, ?_⟩
    intro j
    change arg (-derivWithin c (Icc 0 1) 1 / derivWithin c (Icc 0 1) 0) ≠ 0
    rw [hPeriodicTan, neg_div, div_self hTan, Complex.arg_neg_one]
    exact Real.pi_ne_zero
  obtain ⟨θ, hθ⟩ := hStraight
  have ht : (1 / 2 : ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
  have hne : ∃ z ∈ unitDisc, φ z ≠ 0 :=
    ⟨c (1 / 2), hMem (mem_image_of_mem c ⟨ht.1.le, ht.2.le⟩),
      fun hz => (hθ _ ht).2.2.1 (by rw [hz, zero_mul])⟩
  exact (by decide : ¬ 3 ≤ 1) (three_le_sides_of_flat_chain hφ hne hSide)

end Thurston
