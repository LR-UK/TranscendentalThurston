module

public import TauCeti.Topology.PunctureFilling
public import TauCeti.Topology.Covering.PuncturedDisc

@[expose] public section

/-! # Extending the intermediate maps over the filled cap centres -/

open Function Set Metric TauCeti

noncomputable section

namespace Thurston

local notation "𝔻" => Set.Elem (ball (0 : ℂ) 1)
local notation "𝔻*" => Set.Elem (ball (0 : ℂ) 1 \ {0})

/-- The power map on the closed-off local model extends the punctured
power model across its centre. -/
def filledDiscPow {d : ℕ} (hd : 0 < d) (z : 𝔻) : 𝔻 :=
  ⟨(z : ℂ) ^ d, by
    rw [mem_ball, dist_zero_right, norm_pow]
    have hz : ‖(z : ℂ)‖ < 1 := by simpa only [mem_ball, dist_zero_right] using z.2
    exact pow_lt_one₀ (norm_nonneg _) hz hd.ne'⟩

theorem continuous_filledDiscPow {d : ℕ} (hd : 0 < d) : Continuous (filledDiscPow hd) :=
  (continuous_subtype_val.pow d).subtype_mk _

/-- An intermediate map of the punctured covers extends continuously to
their filled cap spaces. On the full cap disc the extension is the same
power map, including at the centre. -/
theorem continuous_filling_map_of_power_models
    {E Y I J : Type*} [TopologicalSpace E] [TopologicalSpace Y]
    (φ : I → 𝔻* → E) (ψ : J → 𝔻* → Y)
    {f : E → Y} (hf : Continuous f) (κ : I → J) (d : I → ℕ)
    (hd : ∀ i, 0 < d i)
    (hpower : ∀ i z, f (φ i z) = ψ (κ i) (puncturedDiscPow (hd i).ne' z)) :
    let F := PunctureFilling.map (φ := φ) (φ' := ψ) f κ
    Continuous F ∧ ∀ i, F ∘ PunctureFilling.disc φ i =
      PunctureFilling.disc ψ (κ i) ∘ filledDiscPow (hd i) := by
  intro F
  have hFi (x : E) : F (PunctureFilling.incl φ x) = PunctureFilling.incl ψ (f x) :=
    PunctureFilling.map_incl f κ x
  have he (i : I) : F ∘ PunctureFilling.disc φ i =
      PunctureFilling.disc ψ (κ i) ∘ filledDiscPow (hd i) := by
    funext z
    by_cases hz : z = 0
    · subst z
      have hz' : filledDiscPow (hd i) 0 = 0 := by
        apply Subtype.ext
        exact zero_pow (hd i).ne'
      simp only [Function.comp_apply, hz', PunctureFilling.disc_zero]
      exact PunctureFilling.map_center f κ i
    · let u : 𝔻* := ⟨z, z.2, fun h => hz (Subtype.ext h)⟩
      have hu : inclusion sdiff_subset u = z := rfl
      have hu' : filledDiscPow (hd i) z = inclusion sdiff_subset (puncturedDiscPow (hd i).ne' u) := by
        apply Subtype.ext
        exact (TauCeti.coe_puncturedDiscPow_apply _ u).symm
      change F (PunctureFilling.disc φ i z) = PunctureFilling.disc ψ (κ i) (filledDiscPow (hd i) z)
      rw [hu', ← hu, PunctureFilling.disc_inclusion, PunctureFilling.disc_inclusion]
      rw [hFi, hpower]
  refine ⟨PunctureFilling.continuous_iff.2 ⟨?_, ?_⟩, he⟩
  · have hcomp : F ∘ PunctureFilling.incl φ = PunctureFilling.incl ψ ∘ f := funext hFi
    rw [hcomp]
    exact PunctureFilling.continuous_incl.comp hf
  · intro i
    rw [he i]
    exact (PunctureFilling.continuous_disc _).comp (continuous_filledDiscPow (hd i))

end Thurston
