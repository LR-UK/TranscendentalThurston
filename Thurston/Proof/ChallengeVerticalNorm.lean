module

public import Thurston.Proof.ChallengeQuadraticCoordinates
public import Thurston.Proof.ChallengeFoliationCoordinates
public import Thurston.Proof.ChallengeClassicalBridge
public import Thurston.Proof.ChallengeTeichDistance
public import Thurston.Proof.ChallengeQuadraticInverse
public import Thurston.Analysis.NormalisedTeichFlatArea
public import Thurston.Foliation.ActualMarkedObstructionRay
public import Thurston.Teichmuller.ExactMarkedTeichmullerRay

@[expose] public section

open Set Function Topology TopologicalSpace LiZhongQC Thurston Thurston.TeichM
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace TranscendentalThurston

universe u
variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  {A : Finset S} {g : ℕ}

theorem puncturedMarkingCarrier (m : MarkedStructure S) :
    (puncturedOpens (m.markImage A)).carrier = (m.marking '' (A : Set S))ᶜ := by
  classical
  change ((m.markImage A : Set m.carrier))ᶜ = _
  rw [MarkedStructure.markImage, Finset.coe_image]

/-- The native finite-area differential in the ambient chart notation
used by the public Hubbard–Masur input. -/
def toPublicMarkedDifferential (m : MarkedStructure S)
    (q : puncturedOpens (m.markImage A) → ℂ → ℂ)
    (hq : IsHolQuadDiff q) (hFin : quadDiffNorm q ≠ ⊤) :
    IntegrableQuadraticDifferential (publicMarkedStructure m).surface
      ((publicMarkedStructure m).marking '' (A : Set S)) :=
  ⟨ambientDifferential (X := m.carrier) (puncturedOpens (m.markImage A)) q, by
    haveI : SecondCountableTopology m.carrier := m.marking.symm.secondCountableTopology
    change IsHolomorphicDifferential 2 (m.marking '' (A : Set S))ᶜ _ ∧
      ∃ a ≠ (⊤ : ℝ≥0∞), HasQuadraticArea (m.marking '' (A : Set S))ᶜ _ a
    rw [← puncturedMarkingCarrier m]
    exact ⟨isHolomorphicDifferential_ambient _ hq,
      quadDiffNorm q, hFin, hasQuadraticArea_ambient hq⟩⟩

private theorem nativeNorm_of_publicArea (m : MarkedStructure S)
    {q : puncturedOpens (m.markImage A) → ℂ → ℂ} {area : ℝ≥0∞} (hq : IsHolQuadDiff q)
    (hArea : HasQuadraticArea (m.marking '' (A : Set S))ᶜ
      (ambientDifferential (puncturedOpens (m.markImage A)) q) area) :
    quadDiffNorm q = area := by
  haveI : SecondCountableTopology m.carrier := m.marking.symm.secondCountableTopology
  let V := puncturedOpens (m.markImage A)
  rw [← puncturedMarkingCarrier m] at hArea
  have hQ := isHolomorphicDifferential_ambient V hq
  have h := quadDiffNorm_restrictDifferential V hQ hArea
  rw [restrict_ambientDifferential V hq] at h
  exact h

theorem base_markedTeichMap
    {m : MarkedStructure S} {q : puncturedOpens A → ℂ → ℂ}
    {r : puncturedOpens (m.markImage A) → ℂ → ℂ} {k : ℝ}
    (h : IsTeichmullerMap (m.puncturedMarking A) q r k) :
    IsTeichmullerMap (((MarkedStructure.base S).puncturedMarking A).symm.trans (m.puncturedMarking A))
      (baseMarkedQuadraticDifferential q) r k := by
  have transport (B : Finset S) (hB : B = A)
      (e : puncturedOpens A ≃ₜ puncturedOpens B)
      (he : ∀ z : puncturedOpens A, (e z : S) = z) :
      IsTeichmullerMap (e.symm.trans (m.puncturedMarking A))
        (cast (congrArg (fun P : Finset S => puncturedOpens P → ℂ → ℂ) hB.symm) q) r k := by
    subst B
    have hE : e = Homeomorph.refl _ := Homeomorph.ext fun z => Subtype.ext (he z)
    subst e
    have hMap : (Homeomorph.refl (puncturedOpens A)).symm.trans (m.puncturedMarking A) =
        m.puncturedMarking A := Homeomorph.ext fun _ => rfl
    rw [hMap]
    exact h
  exact transport ((MarkedStructure.base S).markImage A) (base_markImage_eq A)
    ((MarkedStructure.base S).puncturedMarking A) fun _ => rfl

theorem base_markedQD_norm (q : puncturedOpens A → ℂ → ℂ) :
    quadDiffNorm (baseMarkedQuadraticDifferential q) = quadDiffNorm q := by
  have h (B : Finset S) (hB : B = A) :
      quadDiffNorm (cast (congrArg (fun P : Finset S => puncturedOpens P → ℂ → ℂ) hB.symm) q) =
        quadDiffNorm q := by subst B; rfl
  exact h _ (base_markImage_eq A)

variable (hg : HasGenus S g) (hex : ¬ IsExceptionalType g A.card 0)

local notation "D" => admissibleQDInterior (LZBridge.baseStructure S A hg)
local notation "R" => EuclideanSpace ℝ (Fin (Module.finrank ℝ D))
local notation "M₀" => MarkedStructure.base S
local notation "O" => publicMarkedStructure (MarkedStructure.base S)

theorem base_markedQD_holo {q : puncturedOpens A → ℂ → ℂ} (hq : IsHolQuadDiff q) :
    IsHolQuadDiff (baseMarkedQuadraticDifferential q) := by
  have h (B : Finset S) (hB : B = A) :
      IsHolQuadDiff (cast (congrArg (fun P : Finset S => puncturedOpens P → ℂ → ℂ) hB.symm) q) := by
    subst B
    exact hq
  exact h _ (base_markImage_eq A)

def publicBaseDifferential (e : D ≃ₗ[ℝ] R) (v : R) :
    IntegrableQuadraticDifferential (O).surface ((O).marking '' (A : Set S)) :=
  toPublicMarkedDifferential M₀ (baseMarkedQuadraticDifferential (e.symm v).1)
    (base_markedQD_holo ((admissibleQDInterior_holomorphic _).1 _ (e.symm v).2))
    ((base_markedQD_norm _).trans_ne (quadDiffNorm_ne_top_of_admissible _ hex (e.symm v).2))

theorem publicBaseDifferential_unit (e : D ≃ₗ[ℝ] R) {v : R}
    (hUnit : quadDiffNorm (e.symm v).1 = 1) :
    HasQuadraticArea ((O).marking '' (A : Set S))ᶜ (publicBaseDifferential hg hex e v).1 1 := by
  letI : SecondCountableTopology (M₀).carrier := (M₀).marking.symm.secondCountableTopology
  rw [← hUnit, ← base_markedQD_norm (e.symm v).1]
  change HasQuadraticArea ((M₀).marking '' (A : Set S))ᶜ
    (ambientDifferential (puncturedOpens ((M₀).markImage A)) (baseMarkedQuadraticDifferential (e.symm v).1))
    (quadDiffNorm (baseMarkedQuadraticDifferential (e.symm v).1))
  rw [← puncturedMarkingCarrier M₀]
  exact hasQuadraticArea_ambient (base_markedQD_holo ((admissibleQDInterior_holomorphic _).1 _ (e.symm v).2))

end TranscendentalThurston


