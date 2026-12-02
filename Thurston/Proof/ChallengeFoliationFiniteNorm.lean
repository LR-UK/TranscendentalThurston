module
public import Thurston.Proof.ChallengeFoliationCoordinates
public import Thurston.Proof.ChallengeQCEquivalence
public import Thurston.Foliation.NormCompactness

@[expose] public section

open Set
open scoped Manifold ContDiff ENNReal

namespace TranscendentalThurston

universe u
variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]

/-- Finiteness of the foliation norm transfers to every marked structure. -/
theorem foliationNormSq_ne_top_of_native_markings (A : Finset S)
    (m n : Thurston.MarkedStructure S)
    (F : MeasuredFoliation surfacePredicates (publicMarkedStructure m) (A : Set S)) :
    foliationNormSq surfacePredicates (publicMarkedStructure n) F.1 ≠ ⊤ := by
  rw [foliationNormSq_eq_native A n]
  exact (Thurston.normSq_ne_top_iff_of_markings m n (foliationCoordinates A F.1)).mp
    ((foliationNormSq_eq_native A m F.1) ▸ F.2.2)

/-- Turn the same conformal structure into the native marked record. -/
noncomputable def nativeMarkedStructure (X : MarkedSurface surfacePredicates S) :
    Thurston.MarkedStructure S where
  carrier := X.surface.carrier
  marking := X.marking
  isQuasiconformal := (analyticallyQuasiregularOn_iff_isQuasiconformal X.marking).mp X.quasiconformal

@[simp]
theorem publicMarkedStructure_native (X : MarkedSurface surfacePredicates S) :
    publicMarkedStructure (nativeMarkedStructure X) = X := by
  rcases X with ⟨⟨X⟩, f, hf⟩
  rfl

/-- The public norm is finite in every marking once finite at its base. -/
theorem foliationNormSq_ne_top_of_markings (A : Finset S)
    (X Y : MarkedSurface surfacePredicates S)
    (F : MeasuredFoliation surfacePredicates X (A : Set S)) :
    foliationNormSq surfacePredicates Y F.1 ≠ ⊤ := by
  have hX := publicMarkedStructure_native X
  have hY := publicMarkedStructure_native Y
  generalize hm : nativeMarkedStructure X = m at hX
  generalize hn : nativeMarkedStructure Y = n at hY
  subst X
  subst Y
  exact foliationNormSq_ne_top_of_native_markings A m n F

end TranscendentalThurston

