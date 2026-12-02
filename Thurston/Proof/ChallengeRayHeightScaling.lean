module

public import Thurston.Proof.ChallengeHeightTransport

@[expose] public section

open Set Function Filter Topology TopologicalSpace MeasureTheory Thurston LiZhongQC
open scoped Manifold ContDiff ENNReal NNReal Interval

noncomputable section
namespace TranscendentalThurston

universe u
variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S}

local notation "P" => surfacePredicates

private theorem HasFlatVariations.vertical_nonneg
    {m : MarkedSurface P S} {q : m.surface.carrier → ℂ → ℂ} {β : CurveClass P (A : Set S)}
    {h v : ℝ} (hVar : HasFlatVariations P m (A : Set S) q β h v) : 0 ≤ v := by
  obtain ⟨-, -, -, -, -, n, τ, -, p, b, hτ, -, -, -, -, hV⟩ := hVar
  rw [hV]
  exact Finset.sum_nonneg fun i _ => intervalIntegral.integral_nonneg
    (hτ (Fin.castSucc_lt_succ (i := i))).le (fun _ _ => abs_nonneg _)

set_option maxHeartbeats 1200000 in
/-- The two scaled upper height bounds give the marked collar-regular
length estimate when both heights can be approached simultaneously. -/
theorem hasRegularRayLengthBound_hubbardMasur
    (m₀ : MarkedStructure S)
    (G : MeasuredFoliationGeometry P (A : Set S) (publicMarkedStructure m₀))
    (q : puncturedOpens (m₀.markImage A) → ℂ → ℂ) (hq : IsHolQuadDiff q)
    (hFin : quadDiffNorm q ≠ ⊤)
    (hSim : ∀ m : MarkedStructure S, HasSimultaneousHeightApproximation P (A : Set S) (publicMarkedStructure m))
    (m : MarkedStructure S) (t : ℝ≥0) (r : puncturedOpens (m.markImage A) → ℂ → ℂ)
    (hT : IsTeichmullerMap ((m₀.puncturedMarking A).symm.trans (m.puncturedMarking A)) q r
      (teichRayParameter t)) :
    HasRegularRayLengthBound m (((Real.exp (-(2 * (t : ℝ))) : ℝ) : ℂ) • r) t
      (foliationCoordinates A ((G.hubbardMasur (publicMarkedStructure m₀)).choose
        (toPublicMarkedDifferential m₀ q hq hFin)).1)
      (foliationCoordinates A (horizontalOfHubbardMasur G m₀ q hq hFin).1) := by
  let Q₀ := toPublicMarkedDifferential m₀ q hq hFin
  let V := puncturedOpens (m₀.markImage A)
  let W := puncturedOpens (m.markImage A)
  let r₁ : W → ℂ → ℂ := ((Real.exp (-(2 * (t : ℝ)))) : ℂ) • r
  have hR : IsHolQuadDiff r₁ := (holQuadDiffSubmodule W).smul_mem _ hT.terminal
  have hRfin : quadDiffNorm r₁ ≠ ⊤ := by
    letI : SecondCountableTopology V := (m₀.puncturedMarking A).symm.secondCountableTopology
    letI : SecondCountableTopology W := (m.puncturedMarking A).symm.secondCountableTopology
    letI : MeasurableSpace V := borel V
    letI : BorelSpace V := ⟨rfl⟩
    letI : MeasurableSpace W := borel W
    letI : BorelSpace W := ⟨rfl⟩
    exact (quadDiffNorm_normalised_teichmuller hT (stretch_teichRayParameter t.2)).trans_ne hFin
  let Q₁ := toPublicMarkedDifferential m r₁ hR hRfin
  apply hasRegularRayLengthBound_of_height_bounds m t _ _ r₁ hR hRfin (hSim m)
  intro c
  let β := (curveClassEquiv A).symm (Quotient.mk _ c)
  let H (X : MarkedSurface P S) (q : X.surface.carrier → ℂ → ℂ) :=
    {h : ℝ | ∃ v, HasFlatVariations P X (A : Set S) q β h v}
  let J (X : MarkedSurface P S) (q : X.surface.carrier → ℂ → ℂ) :=
    {v : ℝ | ∃ h, HasFlatVariations P X (A : Set S) q β h v}
  let X₀ := publicMarkedStructure m₀
  let X₁ := publicMarkedStructure m
  obtain ⟨h₀, v₀, hVar₀, -, -⟩ := hSim m₀ Q₀ β 1 zero_lt_one
  have hH₀ : 0 ≤ sInf (H X₀ Q₀.1) := le_csInf ⟨h₀, v₀, hVar₀⟩ fun _ ⟨_, hv⟩ => hv.horizontal_nonneg
  have hJ₀ : 0 ≤ sInf (J X₀ Q₀.1) := le_csInf ⟨v₀, h₀, hVar₀⟩ fun _ ⟨_, hv⟩ => hv.vertical_nonneg
  have hHread : (foliationCoordinates A ((G.hubbardMasur X₀).choose Q₀).1 (Quotient.mk _ c)).toReal =
      sInf (H X₀ Q₀.1) := by
    exact (congrArg ENNReal.toReal (nativeFoliationCoordinates_height G m₀ Q₀ (Quotient.mk _ c))).trans
      (ENNReal.toReal_ofReal hH₀)
  let Qn := toPublicMarkedDifferential m₀ (-q) ((holQuadDiffSubmodule V).neg_mem hq)
    ((quadDiffNorm_neg q).trans_ne hFin)
  have hQn : Qn.1 = -Q₀.1 := ambientDifferential_neg V q
  have hJn : sInf (H X₀ Qn.1) = sInf (J X₀ Q₀.1) := by
    rw [hQn]
    exact (sInf_verticalVariation_eq_sInf_horizontalVariation_neg Q₀.1 β).symm
  have hJread : (foliationCoordinates A (horizontalOfHubbardMasur G m₀ q hq hFin).1 (Quotient.mk _ c)).toReal =
      sInf (J X₀ Q₀.1) := by
    change (foliationCoordinates A ((G.hubbardMasur X₀).choose Qn).1 (Quotient.mk _ c)).toReal = _
    refine (congrArg ENNReal.toReal (nativeFoliationCoordinates_height G m₀ Qn (Quotient.mk _ c))).trans ?_
    change (ENNReal.ofReal (sInf (H X₀ Qn.1))).toReal = _
    rw [hJn, ENNReal.toReal_ofReal hJ₀]
  change sInf (H X₁ Q₁.1) ≤ _ ∧ sInf (J X₁ Q₁.1) ≤ _
  rw [hHread, hJread]
  exact stretchedVariationInfBounds m₀ m t.2 hT hFin (hSim m₀) c

end TranscendentalThurston

#print axioms TranscendentalThurston.hasRegularRayLengthBound_hubbardMasur