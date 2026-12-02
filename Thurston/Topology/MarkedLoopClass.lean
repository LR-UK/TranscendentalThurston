module

public import Thurston.Foliation.Basic

@[expose] public section

/-! # Essentiality and peripherality depend only on the unoriented marked class -/

open LiZhongQC

namespace Thurston

variable {S : Type*} [TopologicalSpace S] [T2Space S] {A : Finset S}
  {α β : C(Circle, puncturedOpens A)}

/-- Essentiality is preserved by either orientation of the class. -/
theorem UnorientedHomotopic.essential_iff (h : UnorientedHomotopic α β) :
    IsEssentialLoop α ↔ IsEssentialLoop β := by
  have rev {γ : C(Circle, puncturedOpens A)} (he : IsEssentialLoop γ) :
      IsEssentialLoop (reverseLoop γ) := by
    intro y hy
    have H := homotopic_reverseLoop hy
    rw [reverseLoop_reverseLoop] at H
    exact he y H
  rcases h with h | h
  · exact ⟨fun he y hy => he y (h.trans hy), fun he y hy => he y (h.symm.trans hy)⟩
  · have h₁ : IsEssentialLoop α ↔ IsEssentialLoop (reverseLoop β) :=
      ⟨fun he y hy => he y (h.trans hy), fun he y hy => he y (h.symm.trans hy)⟩
    refine h₁.trans ⟨fun he => ?_, rev⟩
    simpa only [reverseLoop_reverseLoop] using rev he

/-- Ordinary free homotopy preserves the peripheral property. -/
theorem IsPeripheralLoop.of_homotopic (h : IsPeripheralLoop A α) (H : α.Homotopic β) :
    IsPeripheralLoop A β := by
  obtain ⟨a, ha, h⟩ := h
  exact ⟨a, ha, fun U hU => by
    obtain ⟨c, hc, hcu⟩ := h U hU
    exact ⟨c, hc.trans H, hcu⟩⟩

/-- The orientation-reversed peripheral loop is peripheral at the same mark. -/
theorem IsPeripheralLoop.reverseLoop (h : IsPeripheralLoop A α) :
    IsPeripheralLoop A (reverseLoop α) := by
  obtain ⟨a, ha, h⟩ := h
  exact ⟨a, ha, fun U hU => by
    obtain ⟨c, hc, hcu⟩ := h U hU
    exact ⟨Thurston.reverseLoop c, homotopic_reverseLoop hc, fun t => hcu t⁻¹⟩⟩

/-- Peripherality is preserved by either orientation of the class. -/
theorem UnorientedHomotopic.peripheral_iff (h : UnorientedHomotopic α β) :
    IsPeripheralLoop A α ↔ IsPeripheralLoop A β := by
  rcases h with h | h
  · exact ⟨fun hp => hp.of_homotopic h, fun hp => hp.of_homotopic h.symm⟩
  · refine ⟨fun hp => ?_, fun hp => hp.reverseLoop.of_homotopic h.symm⟩
    simpa only [reverseLoop_reverseLoop] using (hp.of_homotopic h).reverseLoop

end Thurston
