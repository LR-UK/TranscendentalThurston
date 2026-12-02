module

public import Thurston.Foliation.ScalarNorm

@[expose] public section

/-! # Weighted simple classes in the finite foliation model -/

open Set Filter Function Topology LiZhongQC
open scoped NNReal ENNReal Manifold ContDiff

noncomputable section
namespace Thurston

universe u
variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S} {o : Teich S (A : Set S)}

namespace FiniteMF

/-- The weighted simple classes are finite if the unit-weight classes are. -/
def weighted
    (hfin : ∀ α : SimpleClass A, teichNormSq o (weightedCurve A 1 α) ≠ ⊤)
    (t : ℝ≥0) (α : SimpleClass A) : FiniteMF o :=
  ⟨weightedCurve A t α, weightedCurve_mem_MF A t α, by
    have h : weightedCurve A t α = fun β => (t : ℝ≥0∞) * weightedCurve A 1 α β := by
      ext β
      simp [weightedCurve]
    rw [h, teichNormSq_scale]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) (hfin α)⟩

/-- The zero foliation in the finite coordinate space. -/
def zero (o : Teich S (A : Set S)) : FiniteMF o :=
  ⟨0, zero_mem_MF A, by
    induction o using Quotient.inductionOn with
    | h m =>
      change normSq m 0 ≠ ⊤
      simp [normSq]⟩

/-- The added zero handles markings with an empty set of simple classes. -/
def simple
    (hfin : ∀ α : SimpleClass A, teichNormSq o (weightedCurve A 1 α) ≠ ⊤) :
    Option (ℝ≥0 × SimpleClass A) → FiniteMF o
  | none => zero o
  | some (t, α) => weighted hfin t α

theorem denseRange_simple
    (hfin : ∀ α : SimpleClass A, teichNormSq o (weightedCurve A 1 α) ≠ ⊤) :
    DenseRange (simple hfin) := by
  intro F
  rw [closure_subtype]
  rcases F.2.1 with h | h
  · refine closure_mono ?_ h
    rintro _ ⟨⟨t, α⟩, rfl⟩
    exact ⟨simple hfin (some (t, α)), mem_range_self _, rfl⟩
  · have he : F.1 = 0 := h
    rw [he]
    exact subset_closure ⟨simple hfin none, mem_range_self _, rfl⟩

/-- A continuous extension of the simple-class intersection formula
is nonnegative, symmetric and homogeneous in the first argument. -/
theorem intersection_properties
    (hfin : ∀ α : SimpleClass A, teichNormSq o (weightedCurve A 1 α) ≠ ⊤)
    (i : FiniteMF o → FiniteMF o → ℝ)
    (hi : Continuous fun p : FiniteMF o × FiniteMF o => i p.1 p.2)
    (h0 : ∀ F, i F (zero o) = 0)
    (hcurves : ∀ F t α, i F (weighted hfin t α) = (t : ℝ) * (F.1 α).toReal) :
    (∀ H L, 0 ≤ i H L) ∧ (∀ H L, i H L = i L H) ∧
      (∀ H L (c : ℝ≥0), i (H.scale c) L = (c : ℝ) * i H L) := by
  have hd := denseRange_simple hfin
  refine ⟨?_, ?_, ?_⟩
  · intro H L
    have hc : Continuous fun L : FiniteMF o => i H L := hi.comp (continuous_const.prodMk continuous_id)
    refine hd.induction_on L (isClosed_le continuous_const hc) ?_
    intro p
    rcases p with _ | ⟨t, α⟩
    · simp [simple, h0]
    · simpa [simple, hcurves] using mul_nonneg t.2 (ENNReal.toReal_nonneg (a := H.1 α))
  · refine hd.induction_on₂ (isClosed_eq hi (hi.comp continuous_swap)) ?_
    intro p q
    rcases p with _ | ⟨t, α⟩ <;> rcases q with _ | ⟨r, β⟩
    · rfl
    · change i (zero o) (weighted hfin r β) = i (weighted hfin r β) (zero o)
      rw [hcurves, h0]
      simp [zero]
    · change i (weighted hfin t α) (zero o) = i (zero o) (weighted hfin t α)
      rw [h0, hcurves]
      simp [zero]
    · change i (weighted hfin t α) (weighted hfin r β) =
        i (weighted hfin r β) (weighted hfin t α)
      rw [hcurves, hcurves]
      simp only [weighted, weightedCurve, ENNReal.toReal_mul, ENNReal.coe_toReal]
      rw [SimpleClass.int_comm α β]
      ring
  · intro H L c
    have h₁ : Continuous fun K : FiniteMF o => i (H.scale c) K :=
      hi.comp (continuous_const.prodMk continuous_id)
    have h₂ : Continuous fun K : FiniteMF o => (c : ℝ) * i H K :=
      continuous_const.mul (hi.comp (continuous_const.prodMk continuous_id))
    apply congrFun (hd.equalizer h₁ h₂ ?_) L
    funext p
    rcases p with _ | ⟨t, α⟩
    · simp [simple, h0]
    · simp only [comp_apply, simple, hcurves, FiniteMF.scale, ENNReal.toReal_mul, ENNReal.coe_toReal]
      ring

end FiniteMF
end Thurston
