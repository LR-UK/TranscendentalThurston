module

public import Thurston.Levy.FilledPowerMaps
public import Mathlib.Topology.Maps.Proper.Basic

@[expose] public section

/-! # Compactness after filling the ends of a finite component cover -/

open Set Metric Topology TauCeti

noncomputable section

namespace Thurston

local notation "𝔻" => Set.Elem (ball (0 : ℂ) 1)
local notation "𝔻*" => Set.Elem (ball (0 : ℂ) 1 \ {0})

/-- If the filled surface is compact, deleting every sufficiently small
punctured end from the original surface leaves a compact set. -/
theorem isCompact_punctured_core_of_compact_filling
    {X J : Type*} [TopologicalSpace X] (ψ : J → 𝔻* → X)
    (hψ : ∀ j, IsOpenEmbedding (ψ j)) [CompactSpace (PunctureFilling ψ)]
    {s : ℝ} (hs : 0 < s) :
    IsCompact (⋃ j, ψ j '' {z | ‖(z : ℂ)‖ < s})ᶜ := by
  let hole (j : J) := PunctureFilling.disc ψ j '' {z : 𝔻 | ‖(z : ℂ)‖ < s}
  let K := (⋃ j, hole j)ᶜ
  let e := PunctureFilling.incl ψ
  have he : IsOpenEmbedding e := PunctureFilling.isOpenEmbedding_incl fun j => (hψ j).continuous
  have hKo : IsClosed K := (isOpen_iUnion fun j =>
    (PunctureFilling.isOpenEmbedding_disc (fun k => (hψ k).continuous) (hψ j)).isOpenMap _
      (isOpen_lt continuous_subtype_val.norm continuous_const)).isClosed_compl
  have hKi : K ⊆ range e := by
    apply PunctureFilling.induction
    · intro x _
      exact mem_range_self x
    · intro j hj
      exfalso
      apply hj
      exact mem_iUnion.2 ⟨j, 0, by simpa using hs, PunctureFilling.disc_zero j⟩
  have hp : e ⁻¹' K = (⋃ j, ψ j '' {z | ‖(z : ℂ)‖ < s})ᶜ := by
    change PunctureFilling.incl ψ ⁻¹' (⋃ j, hole j)ᶜ = _
    rw [preimage_compl, preimage_iUnion]
    congr 1
    apply iUnion_congr
    intro j
    dsimp [hole]
    rw [PunctureFilling.incl_preimage_image_disc]
    rfl
  rw [← hp]
  exact he.isEmbedding.isCompact_preimage' hKo.isCompact hKi

/-- A proper map on the interiors and complete finite power models over
the ends of a compact target give a compact filled source surface. -/
theorem compactSpace_punctureFilling_of_proper_power_cover
    {E X I J : Type*} [TopologicalSpace E] [TopologicalSpace X] [Finite I]
    (φ : I → 𝔻* → E) (ψ : J → 𝔻* → X)
    (hφ : ∀ i, IsOpenEmbedding (φ i)) (hψ : ∀ j, IsOpenEmbedding (ψ j))
    [CompactSpace (PunctureFilling ψ)] {p : E → X} (hp : IsProperMap p)
    (κ : I → J) (d : I → ℕ) (hd : ∀ i, 0 < d i)
    (hpower : ∀ i z, p (φ i z) = ψ (κ i) (puncturedDiscPow (hd i).ne' z))
    (hcover : ∀ x : E, p x ∈ ⋃ j, range (ψ j) → ∃ i, x ∈ range (φ i))
    (hsep : Pairwise fun i j => Disjoint (range (ψ i)) (range (ψ j))) :
    CompactSpace (PunctureFilling φ) := by
  obtain ⟨D, hD⟩ := (finite_range d).bddAbove
  let s := (1 / 2 : ℝ) ^ D
  have hs : 0 < s := by dsimp [s]; positivity
  let K := (⋃ j, ψ j '' {z | ‖(z : ℂ)‖ < s})ᶜ
  have hK : IsCompact K := isCompact_punctured_core_of_compact_filling ψ hψ hs
  let L := (⋃ i, φ i '' {z | ‖(z : ℂ)‖ < (1 / 2 : ℝ)})ᶜ
  have hL : IsClosed L := (isOpen_iUnion fun i => (hφ i).isOpenMap _
    (isOpen_lt continuous_subtype_val.norm continuous_const)).isClosed_compl
  apply PunctureFilling.compactSpace (r := 1 / 2) (by norm_num)
  apply (hp.isCompact_preimage hK).of_isClosed_subset hL
  intro x hx
  by_contra hpx
  have hmem : p x ∈ ⋃ j, ψ j '' {z | ‖(z : ℂ)‖ < s} := not_not.1 hpx
  obtain ⟨j, v, hv, hvx⟩ := mem_iUnion.1 hmem
  obtain ⟨i, w, rfl⟩ := hcover x (mem_iUnion.2 ⟨j, ⟨v, hvx⟩⟩)
  have he : ψ (κ i) (puncturedDiscPow (hd i).ne' w) = ψ j v :=
    (hpower i w).symm.trans hvx.symm
  have hκ : κ i = j := by
    by_contra hne
    exact Set.disjoint_left.1 (hsep hne) (mem_range_self _) ⟨v, he.symm⟩
  subst j
  have hz := (hψ (κ i)).injective he
  have hpow : ‖(w : ℂ)‖ ^ d i < s := by
    change ‖(v : ℂ)‖ < s at hv
    rw [← hz, coe_puncturedDiscPow_apply, norm_pow] at hv
    exact hv
  have hhalf : ‖(w : ℂ)‖ < (1 / 2 : ℝ) := by
    by_contra! hh
    have hde : s ≤ (1 / 2 : ℝ) ^ d i :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (hD (mem_range_self i))
    exact hpow.not_ge (hde.trans (pow_le_pow_left₀ (by norm_num) hh _))
  exact hx (mem_iUnion.2 ⟨i, w, hhalf, rfl⟩)

end Thurston
