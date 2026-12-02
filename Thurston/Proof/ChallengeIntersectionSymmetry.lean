module

public import Thurston.Proof.ChallengeFoliationCoordinates

@[expose] public section

open Set Function Topology Thurston LiZhongQC
open scoped ENNReal NNReal Manifold ContDiff

namespace TranscendentalThurston

universe u
variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S}
  {O : MarkedSurface surfacePredicates S}

local notation "P" => surfacePredicates
local notation "MF" => MeasuredFoliation P O (A : Set S)
local notation "Geom" => MeasuredFoliationGeometry P (A : Set S) O

/-- The weighted points and the zero foliation are dense in the
finite-norm subtype. -/
theorem dense_weightedMeasuredFoliations (G : Geom) :
    Dense {F : MF | F.1 = 0 ∨ ∃ (w : ℝ≥0) (α : CurveClass P (A : Set S)), F.1 = weightedCurve P w α} := by
  let D := {F : MF | F.1 = 0 ∨ ∃ (w : ℝ≥0) (α : CurveClass P (A : Set S)), F.1 = weightedCurve P w α}
  intro F
  rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
  rcases F.2.1 with hF | hF
  · apply closure_mono _ hF
    rintro J ⟨w, α, rfl⟩
    obtain ⟨H, hH, -⟩ := G.weighted w α
    exact ⟨H, Or.inr ⟨w, α, hH⟩, hH⟩
  · exact subset_closure ⟨F, Or.inl hF, rfl⟩

private theorem publicGeometricIntersection_symm
    (α β : CurveClass P (A : Set S)) :
    geometricIntersection P α β = geometricIntersection P β α := by
  rw [geometricIntersection_eq_native, geometricIntersection_eq_native, SimpleClass.int_comm]

private theorem normSq_of_zero_coords (F : MF) (h : F.1 = 0) : foliationNormSq P O F.1 = 0 := by
  rw [h]
  simp [foliationNormSq]

/-- Symmetry of the foliation pairing follows from continuity, its
values on weighted curves, and its upper norm bound. -/
theorem symmetric_intersection_of_weighted_and_continuous (G : Geom)
    (hNorm : ∀ F H : MF, G.intersection F H ^ 2 ≤ foliationNormSq P O F.1 * foliationNormSq P O H.1)
    (F H : MF) :
    G.intersection F H = G.intersection H F := by
  let D := {F : MF | F.1 = 0 ∨ ∃ (w : ℝ≥0) (α : CurveClass P (A : Set S)), F.1 = weightedCurve P w α}
  have hD : Dense D := dense_weightedMeasuredFoliations G
  have hZero (F H : MF) (h : F.1 = 0) : G.intersection F H = 0 := by
    have hB := hNorm F H
    rw [normSq_of_zero_coords F h, zero_mul, le_zero_iff] at hB
    exact eq_zero_of_pow_eq_zero hB
  have hZero' (F H : MF) (h : H.1 = 0) : G.intersection F H = 0 := by
    have hB := hNorm F H
    rw [normSq_of_zero_coords H h, mul_zero, le_zero_iff] at hB
    exact eq_zero_of_pow_eq_zero hB
  have hWeighted (F H : MF) (w : ℝ≥0) (α : CurveClass P (A : Set S))
      (he : H.1 = weightedCurve P w α) : G.intersection F H = (w : ℝ≥0∞) * F.1 α := by
    obtain ⟨J, hJ, hTest⟩ := G.weighted w α
    have heJ : J = H := Subtype.ext (hJ.trans he.symm)
    simpa only [heJ] using hTest F
  let C := {p : MF × MF | G.intersection p.1 p.2 = G.intersection p.2 p.1}
  have hC : IsClosed C := isClosed_eq G.continuous_intersection
    (G.continuous_intersection.comp continuous_swap)
  have hdc : D ×ˢ D ⊆ C := by
    rintro ⟨K, L⟩ ⟨hK, hL⟩
    change G.intersection K L = G.intersection L K
    rcases hK with hK | ⟨w, α, hw⟩
    · exact (hZero K L hK).trans (hZero' L K hK).symm
    rcases hL with hL | ⟨v, β, hv⟩
    · exact (hZero' K L hL).trans (hZero L K hL).symm
    rw [hWeighted K L v β hv, hWeighted L K w α hw, hw, hv]
    simp only [weightedCurve]
    rw [publicGeometricIntersection_symm α β, ← mul_assoc, ← mul_assoc, mul_comm (v : ℝ≥0∞)]
  exact hC.closure_subset_iff.2 hdc ((hD.prod hD) (F, H))

end TranscendentalThurston
