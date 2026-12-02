module

public import Thurston.Levy.CompactFilledCover
public import Thurston.Levy.PathConnectedPuncturedCore

@[expose] public section

/-! # Matching punctured cap cuts under a power covering -/

open Set Function Metric Topology TauCeti
noncomputable section
namespace Thurston

local notation "𝔻*" => Set.Elem (ball (0 : ℂ) 1 \ {0})

/-- Cutting the source at the root radii is exactly the inverse
image of the cut base core. All ends over the base caps are included. -/
theorem preimage_punctured_cap_core_eq_of_power_models
    {E B I J : Type*} {p : E → B}
    (φ : I → 𝔻* → E) (ψ : J → 𝔻* → B)
    (hψ : ∀ j, Injective (ψ j))
    (hsep : Pairwise (Disjoint on fun j => range (ψ j)))
    (κ : I → J) (d : I → ℕ) (hd : ∀ i, 0 < d i)
    (hPower : ∀ i z, p (φ i z) = ψ (κ i) (puncturedDiscPow (hd i).ne' z))
    (hCover : ∀ x, p x ∈ ⋃ j, range (ψ j) → ∃ i, x ∈ range (φ i))
    (r : J → ℝ) (s : I → ℝ) (hs : ∀ i, 0 ≤ s i)
    (hRoot : ∀ i, s i ^ d i = r (κ i)) :
    p ⁻¹' (⋃ j, ψ j '' {z : 𝔻* | ‖(z : ℂ)‖ < r j})ᶜ =
      (⋃ i, φ i '' {z : 𝔻* | ‖(z : ℂ)‖ < s i})ᶜ := by
  rw [preimage_compl]
  congr 1
  ext x
  constructor
  · intro hx
    obtain ⟨j, z, hz, he⟩ := mem_iUnion.1 (show p x ∈ ⋃ j, ψ j '' {z : 𝔻* | ‖(z : ℂ)‖ < r j} from hx)
    obtain ⟨i, w, rfl⟩ := hCover x (mem_iUnion.2 ⟨j, z, he⟩)
    have hki : κ i = j := by
      by_contra hn
      exact Set.disjoint_left.1 (hsep hn) (show p (φ i w) ∈ range (ψ (κ i)) from
        ⟨puncturedDiscPow (hd i).ne' w, (hPower i w).symm⟩) ⟨z, he⟩
    have heq : ψ (κ i) z = ψ (κ i) (puncturedDiscPow (hd i).ne' w) := by
      rw [hki, he, hPower i w, hki]
    have hzw : z = puncturedDiscPow (hd i).ne' w := hψ (κ i) heq
    change ‖(z : ℂ)‖ < r j at hz
    rw [hzw, coe_puncturedDiscPow_apply, norm_pow, ← hki, ← hRoot i] at hz
    exact mem_iUnion.2 ⟨i, w, (pow_lt_pow_iff_left₀ (norm_nonneg _) (hs i) (hd i).ne').1 hz, rfl⟩
  · intro hx
    obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 hx
    refine mem_iUnion.2 ⟨κ i, puncturedDiscPow (hd i).ne' w, ?_, (hPower i w).symm⟩
    change ‖((puncturedDiscPow (hd i).ne' w : 𝔻*) : ℂ)‖ < r (κ i)
    rw [coe_puncturedDiscPow_apply, norm_pow, ← hRoot i]
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (hs i) (hd i).ne').2 hw

end Thurston
