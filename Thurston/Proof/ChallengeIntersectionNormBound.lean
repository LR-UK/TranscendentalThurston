module

public import Thurston.Proof.ChallengeIntersectionSymmetry

@[expose] public section

open Set Function Topology
open scoped ENNReal NNReal Manifold ContDiff

namespace TranscendentalThurston

universe u
variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S}
  {O : MarkedSurface surfacePredicates S}

local notation "P" => surfacePredicates
local notation "MF" => MeasuredFoliation P O (A : Set S)
local notation "Geom" => MeasuredFoliationGeometry P (A : Set S) O

/-- Scaling a weighted simple curve scales its squared norm quadratically. -/
theorem foliationNormSq_weighted_mul (X : MarkedSurface P S) (w : ℝ≥0)
    (α : CurveClass P (A : Set S)) :
    foliationNormSq P X (weightedCurve P w α) =
      (w : ℝ≥0∞) ^ 2 * foliationNormSq P X (weightedCurve P 1 α) := by
  unfold foliationNormSq
  rw [ENNReal.mul_iSup]
  simp only [weightedCurve, ENNReal.coe_one, one_mul, mul_pow, mul_assoc]

/-- The norm upper bound for the intersection pairing follows from
weighted-curve tests and continuity of the finite-area norm. -/
theorem intersection_norm_bound_of_continuous_sq (G : Geom) (X : MarkedSurface P S)
    (hCurve : Nonempty (CurveClass P (A : Set S)))
    (hM : ∀ α : CurveClass P (A : Set S), curveModulus P X α ∈ Ioo 0 ⊤)
    (hDual : ∀ α : CurveClass P (A : Set S),
      foliationNormSq P X (weightedCurve P 1 α) * curveModulus P X α = 1)
    (hContinuous : Continuous (fun F : MF => foliationNormSq P X F.1))
    (F H : MF) (hFinite : foliationNormSq P X F.1 ≠ ⊤) : G.intersection F H ^ 2 ≤ foliationNormSq P X F.1 * foliationNormSq P X H.1 := by
  let D := {F : MF | F.1 = 0 ∨ ∃ (w : ℝ≥0) (α : CurveClass P (A : Set S)), F.1 = weightedCurve P w α}
  have hD : Dense D := dense_weightedMeasuredFoliations G
  let C := {H : MF | G.intersection F H ^ 2 ≤ foliationNormSq P X F.1 * foliationNormSq P X H.1}
  have hEval : Continuous (fun H : MF => G.intersection F H) :=
    G.continuous_intersection.comp (continuous_const.prodMk continuous_id)
  have hClosed : IsClosed C := isClosed_le ((ENNReal.continuous_pow 2).comp hEval)
    ((ENNReal.continuous_const_mul hFinite).comp hContinuous)
  have hWeighted (H : MF) (w : ℝ≥0) (α : CurveClass P (A : Set S)) (he : H.1 = weightedCurve P w α) :
      H ∈ C := by
    obtain ⟨J, hJ, hEval⟩ := G.weighted w α
    have hEq : J = H := Subtype.ext (hJ.trans he.symm)
    have hPair : G.intersection F H = (w : ℝ≥0∞) * F.1 α := by simpa only [hEq] using hEval F
    let m := curveModulus P X α
    have hm₀ : m ≠ 0 := (hM α).1.ne'
    have hmfin : m ≠ ⊤ := (hM α).2.ne
    change G.intersection F H ^ 2 ≤ foliationNormSq P X F.1 * foliationNormSq P X H.1
    apply (ENNReal.mul_le_mul_iff_left hm₀ hmfin).1
    rw [hPair, mul_pow, mul_assoc, mul_assoc, he, foliationNormSq_weighted_mul,
      mul_assoc ((w : ℝ≥0∞) ^ 2), hDual α, mul_one]
    rw [mul_comm (foliationNormSq P X F.1)]
    exact mul_le_mul' le_rfl (le_iSup (fun β : CurveClass P (A : Set S) =>
      F.1 β ^ 2 * curveModulus P X β) α)
  have hSub : D ⊆ C := by
    intro H hH
    rcases hH with hH | ⟨w, α, hw⟩
    · obtain ⟨α⟩ := hCurve
      exact hWeighted H 0 α (hH.trans (by funext β; simp [weightedCurve]))
    · exact hWeighted H w α hw
  exact hClosed.closure_subset_iff.2 hSub (hD H)

end TranscendentalThurston
