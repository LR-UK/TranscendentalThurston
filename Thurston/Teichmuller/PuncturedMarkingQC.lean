module

public import Thurston.Teichmuller.LZBridge

@[expose] public section

/-! # Quasiconformal distortion of the exact punctured marking -/

open Set Topology LiZhongQC Thurston.LZBridge
open scoped Manifold ContDiff
noncomputable section

namespace Thurston.MarkedStructure

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]

/-- Restrict the exact relative marking to the labelled punctured
surfaces with its original quasiconformal bound. -/
theorem isKQuasiconformal_relative_punctured (m n : MarkedStructure S) (A : Finset S)
    {K : ℝ} (hK : IsKQuasiconformal K (m.marking.symm.trans n.marking)) :
    IsKQuasiconformal K ((m.puncturedMarking A).symm.trans (n.puncturedMarking A)) := by
  let e := m.marking.symm.trans n.marking
  have h (x : m.carrier) :
      x ∈ puncturedOpens (m.markImage A) ↔ e x ∈ puncturedOpens (n.markImage A) := by
    obtain ⟨x, rfl⟩ := m.marking.surjective x
    change m.marking x ∈ puncturedOpens (m.markImage A) ↔
      n.marking (m.marking.symm (m.marking x)) ∈ puncturedOpens (n.markImage A)
    rw [m.marking.symm_apply_apply, mem_puncturedOpens_iff, mem_puncturedOpens_iff,
      m.mem_markImage, n.mem_markImage]
  let R : puncturedOpens (m.markImage A) ≃ₜ puncturedOpens (n.markImage A) := e.subtype h
  have hr : IsKQCRS R K := s32w_isKQCRS_restrict_opens (e := e) (fun y => rfl) hK
  have he : R = (m.puncturedMarking A).symm.trans (n.puncturedMarking A) := by
    ext y
    rfl
  rw [he] at hr
  exact hr

/-- The canonical relative marking and its punctured restriction
are both quasiconformal. -/
theorem exists_relative_punctured_quasiconformal (m n : MarkedStructure S) (A : Finset S) :
    ∃ K, IsKQuasiconformal K (m.marking.symm.trans n.marking) ∧
      IsKQuasiconformal K ((m.puncturedMarking A).symm.trans (n.puncturedMarking A)) := by
  obtain ⟨K, hK⟩ := m.isQuasiconformal.symm.trans n.isQuasiconformal
  exact ⟨K, hK, m.isKQuasiconformal_relative_punctured n A hK⟩

end Thurston.MarkedStructure
