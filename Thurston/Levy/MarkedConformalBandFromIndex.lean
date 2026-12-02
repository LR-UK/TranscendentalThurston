module

public import Thurston.Levy.ConformalCoreBandExistence
public import Thurston.Teichmuller.MarkedPlaneCovers

@[expose] public section

/-! # Marked conformal bands from the bordered index -/

open Set LiZhongQC
open scoped Manifold ContDiff

namespace Thurston

/-- In the marked ray cases the bordered index gives the conformal band
between flat cores. The one-mark fillings admit plane universal covers. -/
theorem has_marked_conformalBandsBetweenFlatCores_of_borderedIndex
    {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
    [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    {A : Finset S} {g : ℕ} (hg : HasGenus S g)
    (hex : ¬ IsExceptionalType g A.card 0) (hthree : ¬ (g = 0 ∧ A.card = 3))
    (m : MarkedStructure S) (hIndex : HasBorderedQuadraticIndex m.carrier)
    (q : puncturedOpens (m.markImage A) → ℂ → ℂ)
    (hq : IsHolQuadDiff q) (hfin : quadDiffNorm q ≠ ⊤) : HasConformalBandsBetweenFlatCores q := by
  classical
  have : T2Space m.carrier := m.marking.t2Space
  have : ConnectedSpace m.carrier := m.marking.surjective.connectedSpace m.marking.continuous
  have : CompactSpace m.carrier := m.marking.compactSpace
  have : SecondCountableTopology m.carrier := m.marking.symm.secondCountableTopology
  have hGenus : HasGenus m.carrier g :=
    hasGenus_of_homeomorph hg (X := LZBridge.closedRS m.carrier) m.marking
  have hCard : (m.markImage A).card = A.card :=
    Finset.card_image_of_injective _ m.marking.injective
  have hEx : ¬ IsExceptionalType g (m.markImage A).card 0 := by rwa [hCard]
  have h3 : ¬ (g = 0 ∧ (m.markImage A).card = 3) := by rwa [hCard]
  obtain ⟨π, hπ⟩ := exists_isHoloDiscCover_punctured (X := LZBridge.closedRS m.carrier)
    (m.markImage A) hGenus rfl hEx
  intro v w D E hDis hCore
  exact hasConformalBandsBetweenFlatCores_of_borderedQuadraticIndex hGenus hIndex hπ
    (fun a ha => Or.inr (exists_plane_covers_of_erase_mark (m.markImage A) hGenus hEx h3 a ha))
    hq hfin D E hDis hCore

end Thurston

