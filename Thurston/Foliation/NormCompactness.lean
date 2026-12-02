module

public import Thurston.Foliation.Basic

@[expose] public section

/-! # Compact norm sublevels in the measured-foliation coordinate space -/

open Set Topology
open scoped ENNReal Manifold ContDiff

namespace Thurston

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S}

/-- The ambient space of measured-foliation coordinates is compact,
and the measured-foliation coordinate set is closed. -/
theorem isClosed_MF : IsClosed (MF A) :=
  isClosed_closure.union isClosed_singleton

private theorem isClosed_coordinate_sublevel (β : SimpleClass A) (k c : ℝ≥0∞) :
    IsClosed {F : SimpleClass A → ℝ≥0∞ | F β ^ 2 * k ≤ c} := by
  by_cases hc : c = ⊤
  · simp [hc]
  by_cases hk : k = ⊤
  · subst k
    have he : {F : SimpleClass A → ℝ≥0∞ | F β ^ 2 * ⊤ ≤ c} = {F | F β = 0} := by
      ext F
      by_cases hF : F β = 0
      · simp [hF]
      · simp [hF, ENNReal.mul_top (pow_ne_zero _ hF), hc]
    rw [he]
    exact isClosed_eq (continuous_apply β) continuous_const
  · exact isClosed_Iic.preimage ((ENNReal.continuous_mul_const hk).comp
      ((ENNReal.continuous_pow 2).comp (continuous_apply β)))

/-- Norm sublevels are closed by testing one class at a time. -/
theorem isClosed_normSq_sublevel (m : MarkedStructure S) (c : ℝ≥0∞) :
    IsClosed {F : SimpleClass A → ℝ≥0∞ | normSq m F ≤ c} := by
  have he : {F : SimpleClass A → ℝ≥0∞ | normSq m F ≤ c} =
      ⋂ β : SimpleClass A, {F | F β ^ 2 * SimpleClass.mod m β ≤ c} := by
    ext F
    simp [normSq, iSup_le_iff]
  rw [he]
  exact isClosed_iInter fun β => isClosed_coordinate_sublevel β _ _

/-- Every bounded closed norm ball in measured-foliation coordinates
is compact in the topology of intersection numbers. -/
theorem isCompact_MF_normSq_sublevel (m : MarkedStructure S) (c : ℝ≥0∞) :
    IsCompact (MF A ∩ {F : SimpleClass A → ℝ≥0∞ | normSq m F ≤ c}) :=
  (isClosed_MF.inter (isClosed_normSq_sublevel m c)).isCompact

/-- Squared norm is finite in one marking exactly when it is finite
in every marking. This selects the finite foliations in the extended
intersection coordinate space. -/
theorem normSq_ne_top_iff_of_markings (m₁ m₂ : MarkedStructure S)
    (F : SimpleClass A → ℝ≥0∞) : normSq m₁ F ≠ ⊤ ↔ normSq m₂ F ≠ ⊤ := by
  have h (m m' : MarkedStructure S) (hf : normSq m' F ≠ ⊤) : normSq m F ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf)
      (normSq_le_exp_teichDist m m' F)
  exact ⟨h m₂ m₁, h m₁ m₂⟩

/-- Finite norm forces finite coordinates when each test annulus
modulus is positive. -/
theorem coordinate_ne_top_of_normSq_ne_top (m : MarkedStructure S)
    {F : SimpleClass A → ℝ≥0∞} (hF : normSq m F ≠ ⊤)
    (β : SimpleClass A) (hβ : SimpleClass.mod m β ≠ 0) :
    F β ≠ ⊤ := by
  intro h
  have hh := le_normSq m F β
  rw [h, ENNReal.top_pow (by decide : (2 : ℕ) ≠ 0), ENNReal.top_mul hβ] at hh
  exact hF (top_le_iff.mp hh)

end Thurston
