module

public import Thurston.Proof.ChallengeFlatVariationLength
public import Thurston.Proof.ChallengeVerticalNorm

@[expose] public section

open Set Function Topology Thurston LiZhongQC
open scoped Manifold ContDiff ENNReal

noncomputable section
namespace TranscendentalThurston

universe u
variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S}

local notation "P" => surfacePredicates

/-- Simultaneous approximants for the target heights give the
collar-regular native bound once the stretched heights are identified. -/
theorem hasRegularRayLengthBound_of_height_bounds
    (m : MarkedStructure S) (t : ℝ) (G H : SimpleClass A → ℝ≥0∞)
    (q : puncturedOpens (m.markImage A) → ℂ → ℂ)
    (hq : IsHolQuadDiff q) (hqFin : quadDiffNorm q ≠ ⊤)
    (hSim : HasSimultaneousHeightApproximation P (A : Set S) (publicMarkedStructure m))
    (hHeights : ∀ c : CurveRep A,
      let F := ambientDifferential (X := m.carrier) (puncturedOpens (m.markImage A)) q
      let α := (curveClassEquiv A).symm (Quotient.mk _ c)
      (sInf {h : ℝ | ∃ v, HasFlatVariations P (publicMarkedStructure m) (A : Set S) F α h v}) ≤
        Real.exp t * (G (Quotient.mk _ c)).toReal ∧
      (sInf {v : ℝ | ∃ h, HasFlatVariations P (publicMarkedStructure m) (A : Set S) F α h v}) ≤
        Real.exp (-t) * (H (Quotient.mk _ c)).toReal) :
    HasRegularRayLengthBound m q t G H := by
  intro e he r R hBand c ε hε
  let Q := toPublicMarkedDifferential m q hq hqFin
  let α := (curveClassEquiv A).symm (Quotient.mk _ c)
  obtain ⟨h, v, hVar, hh, hv⟩ := hSim Q α (ε / 2) (by positivity)
  obtain ⟨β, hReg, hCls, hLen⟩ :=
    exists_regular_length_le_of_flatVariations m q hq c h v hVar e he r R hBand
  have hB := hHeights c
  dsimp only at hB
  refine ⟨β, hReg, hCls, hLen.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  dsimp only [Q, toPublicMarkedDifferential, α] at hh hv
  linarith [hB.1, hB.2]

end TranscendentalThurston

