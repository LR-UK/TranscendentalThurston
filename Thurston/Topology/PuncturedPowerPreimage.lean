module

public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.LocalAtTarget
public import TauCeti.Analysis.Normed.Module.Connected

@[expose] public section

/-! # Connectedness of a power preimage near a branch point -/

open Set Function Metric Topology

namespace Thurston

/-- The power preimage of a punctured connected neighbourhood of
zero is connected. Every component meets the same small punctured disc. -/
theorem isConnected_preimage_npow_sdiff_zero
    {U : Set ℂ} (hU : IsOpen U) (h0 : 0 ∈ U)
    (hconn : IsConnected (U \ {0})) {d : ℕ} (hd : d ≠ 0) :
    IsConnected ((fun z : ℂ => z ^ d) ⁻¹' (U \ {0})) := by
  let D : Set ℂ := U \ {0}
  let P (z : ℂ) := z ^ d
  let W := P ⁻¹' D
  let _ : NeZero d := ⟨hd⟩
  let _ : ConnectedSpace D := isConnected_iff_connectedSpace.1 hconn
  have hW : IsOpen W := (continuous_pow d).isOpen_preimage _ (hU.sdiff isClosed_singleton)
  let _ : LocallyConnectedSpace W := hW.locallyConnectedSpace
  let q : W → D := D.restrictPreimage P
  have hQopen : IsOpenMap q := (Complex.isOpenQuotientMap_pow d).isOpenMap.restrictPreimage D
  have hQclosed : IsClosedMap q := (isClosedMap_pow ℂ d).restrictPreimage D
  have himg (x : W) : q '' connectedComponent x = univ :=
    IsClopen.eq_univ ⟨hQclosed _ isClosed_connectedComponent, hQopen _ isOpen_connectedComponent⟩
      ⟨q x, mem_image_of_mem _ mem_connectedComponent⟩
  have hmem : P ⁻¹' U ∈ 𝓝 (0 : ℂ) :=
    (continuous_pow d).continuousAt.preimage_mem_nhds (hU.mem_nhds (by simpa [P, zero_pow hd]))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hmem
  let B : Set ℂ := ball 0 r \ {0}
  have hBW : B ⊆ W := fun z hz => ⟨hball hz.1, pow_ne_zero d hz.2⟩
  let t : ℂ := ((r / 2 : ℝ) : ℂ)
  have htn : ‖t‖ = r / 2 := by simp [t, hr.le]
  have ht : t ∈ B :=
    ⟨mem_ball_zero_iff.2 (htn ▸ half_lt_self hr), fun ht =>
      (Complex.ofReal_ne_zero.2 (half_pos hr).ne') ht⟩
  let x₀ : W := ⟨t, hBW ht⟩
  have hnsmall (y : W) (hy : q y = q x₀) : (y : ℂ) ∈ B := by
    have hh : (y : ℂ) ^ d = t ^ d := congrArg Subtype.val hy
    have hnorm := congrArg norm hh
    rw [norm_pow, norm_pow, htn] at hnorm
    constructor
    · apply mem_ball_zero_iff.2
      by_contra! hc
      have hlt : r / 2 < ‖(y : ℂ)‖ := (half_lt_self hr).trans_le hc
      exact (pow_lt_pow_left₀ hlt (half_pos hr).le hd).ne hnorm.symm
    · exact fun he => y.2.2 (by simp [P, (mem_singleton_iff.1 he), zero_pow hd])
  have hBC : IsPreconnected (inclusion hBW '' (univ : Set B)) := by
    have hBpath : IsPathConnected B :=
      TauCeti.isPathConnected_ball_sdiff_singleton (by simp [Complex.rank_real_complex]) 0 hr
    let _ : PathConnectedSpace B := isPathConnected_iff_pathConnectedSpace.1 hBpath
    exact isPreconnected_univ.image (inclusion hBW) (continuous_inclusion hBW).continuousOn
  have hx₀ : x₀ ∈ inclusion hBW '' (univ : Set B) := ⟨⟨t, ht⟩, mem_univ _, rfl⟩
  have heq (x : W) : connectedComponent x = connectedComponent x₀ := by
    have hx : q x₀ ∈ q '' connectedComponent x := by rw [himg]; exact mem_univ _
    obtain ⟨y, hy, hyq⟩ := hx
    have hyB : y ∈ inclusion hBW '' (univ : Set B) :=
      ⟨⟨y, hnsmall y hyq⟩, mem_univ _, Subtype.ext rfl⟩
    exact (connectedComponent_eq hy).trans
      (connectedComponent_eq (hBC.subset_connectedComponent hx₀ hyB)).symm
  let _ : PreconnectedSpace W := preconnectedSpace_iff_connectedComponent.2 fun x =>
    eq_univ_of_forall fun y => by
      rw [heq x, ← heq y]
      exact mem_connectedComponent
  let _ : Nonempty W := ⟨x₀⟩
  exact isConnected_iff_connectedSpace.2 { toPreconnectedSpace := inferInstance, toNonempty := inferInstance }

end Thurston
