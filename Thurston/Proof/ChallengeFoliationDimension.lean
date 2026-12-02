module

public import Thurston.Proof.ChallengeFiniteQDTopology
public import Thurston.Proof.ChallengeAdmissibleQuadraticDifferential
public import Thurston.Proof.ChallengeMeasuredGeometry

@[expose] public section

open Set Function Topology TopologicalSpace LiZhongQC Thurston Thurston.TeichM
open scoped Manifold ContDiff ENNReal

noncomputable section
namespace TranscendentalThurston

universe u
variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  {A : Finset S} {g : ℕ} (hg : HasGenus S g) (hex : ¬ IsExceptionalType g A.card 0)

local notation "D" => admissibleQDInterior (LZBridge.baseStructure S A hg)
local notation "O" => publicMarkedStructure (MarkedStructure.base S)
local notation "R" => EuclideanSpace ℝ (Fin (Module.finrank ℝ D))

/-- The integrable public differentials are the same finite-dimensional
space as the native admissible differentials. -/
def admissiblePublicBaseHomeomorph :
    D ≃ₜ IntegrableQuadraticDifferential (O).surface ((O).marking '' (A : Set S)) := by
  let V := puncturedOpens A
  have hMark : (O).marking '' (A : Set S) = V.carrierᶜ := by
    change (Homeomorph.refl S) '' (A : Set S) = V.carrierᶜ
    simp [V, puncturedOpens]
  rw [hMark]
  let e : D ≃ₜ {q : V → ℂ → ℂ // IsHolQuadDiff q ∧ quadDiffNorm q ≠ ⊤} :=
    { toEquiv := (Equiv.refl (V → ℂ → ℂ)).subtypeEquiv fun q => by
        exact ⟨fun h => ⟨(admissibleQDInterior_holomorphic _).1 _ h,
          quadDiffNorm_ne_top_of_admissible _ hex h⟩, fun h =>
          admissibleQDInterior_of_finite_area A hg h.1 h.2⟩
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }
  exact e.trans (quadraticDifferentialCoordinates V)

/-- The Euclidean foliation coordinates follow from the assumed
Hubbard–Masur correspondence and the verified admissible space. -/
def nativeEuclideanModel_of_hubbardMasur
    (G : MeasuredFoliationGeometry surfacePredicates (A : Set S) O) (e : D ≃ₗ[ℝ] R) :
    FiniteMF (baseMarkedPoint A) ≃ₜ (Fin (Module.finrank ℝ D) → ℝ) :=
  (publicNativeFoliationEquiv A).symm.trans
    ((G.hubbardMasur O).choose.symm.trans
      ((admissiblePublicBaseHomeomorph hg hex).symm.trans (admissibleQDInteriorHomeomorph e)))

end TranscendentalThurston

