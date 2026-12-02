module

public import Thurston.Proof.ChallengeVerticalNorm
public import Thurston.Foliation.NormDualWitness

@[expose] public section

open Set Function Topology LiZhongQC Thurston Thurston.TeichM
open scoped Manifold ContDiff ENNReal

noncomputable section
namespace TranscendentalThurston

universe u
variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  {A : Finset S} {g : ℕ} (hg : HasGenus S g) (hex : ¬ IsExceptionalType g A.card 0)

local notation "D" => admissibleQDInterior (LZBridge.baseStructure S A hg)
local notation "R" => EuclideanSpace ℝ (Fin (Module.finrank ℝ D))
local notation "O" => publicMarkedStructure (MarkedStructure.base S)
local notation "Geom" => MeasuredFoliationGeometry surfacePredicates (A : Set S) O

theorem continuous_publicBaseDifferential (e : D ≃ₗ[ℝ] R) :
    Continuous (publicBaseDifferential hg hex e) := by
  letI : SecondCountableTopology (MarkedStructure.base S).carrier := (MarkedStructure.base S).marking.symm.secondCountableTopology
  apply Continuous.subtype_mk
  apply (continuous_ambientDifferential _).comp
  have h (B : Finset S) (hB : B = A) :
      Continuous (fun v : R => cast (congrArg (fun P : Finset S => puncturedOpens P → ℂ → ℂ) hB.symm)
        (e.symm v).1) := by
    subst B
    exact continuous_admissibleQD_evaluation e
  exact h _ (base_markImage_eq A)

def publicVertical (G : Geom) (e : D ≃ₗ[ℝ] R) (v : R) :
    FiniteMF (baseMarkedPoint A) :=
  (publicNativeFoliationEquiv A) ((G.hubbardMasur O).choose (publicBaseDifferential hg hex e v))

theorem publicVertical_base (G : Geom) (e : D ≃ₗ[ℝ] R) (v : R)
    (hUnit : quadDiffNorm (e.symm v).1 = 1) :
    foliationNorm hg hex (baseMarkedPoint A) (publicVertical hg hex G e v) = 1 := by
  have hQ : HasQuadraticArea ((O).marking '' (A : Set S))ᶜ (publicBaseDifferential hg hex e v).1 1 :=
    publicBaseDifferential_unit hg hex e hUnit
  let m := MarkedStructure.base S
  let V := puncturedOpens (m.markImage A)
  letI : SecondCountableTopology m.carrier := m.marking.symm.secondCountableTopology
  let q := publicBaseDifferential hg hex e v
  let F := (G.hubbardMasur O).choose q
  have hArea := ((G.hubbardMasur O).choose_spec q).1
  have hHolo := q.2.1
  change IsHolomorphicDifferential 2 (m.marking '' (A : Set S))ᶜ q.1 at hHolo
  change HasQuadraticArea (m.marking '' (A : Set S))ᶜ q.1 1 at hQ
  change HasQuadraticArea (m.marking '' (A : Set S))ᶜ q.1 (foliationNormSq surfacePredicates O F.1) at hArea
  rw [← puncturedMarkingCarrier m] at hHolo hArea hQ
  have hF : foliationNormSq surfacePredicates O F.1 = 1 :=
    (quadDiffNorm_restrictDifferential V hHolo hArea).symm.trans
      (quadDiffNorm_restrictDifferential V hHolo hQ)
  change Real.sqrt (normSq m (foliationCoordinates A F.1)).toReal = 1
  rw [← foliationNormSq_eq_native, hF, ENNReal.toReal_one, Real.sqrt_one]

/-- A ray based at the finite-type reference point has the original
compact marking as its base. -/
theorem eq_baseMarkedPoint_of_finiteTypeBaseClass (o : TeichM S A hg hex)
    (ho : toLZTeich hg o = finiteTypeBaseClass hg A) : o = baseMarkedPoint A := by
  have hBase : toLZTeich hg (baseMarkedPoint A) = finiteTypeBaseClass hg A := by
    rw [toLZTeich_mk]
    have h (B : Finset S) (hB : B = A)
        (e : puncturedOpens A ≃ₜ puncturedOpens B) (he : IsQCRS e)
        (hE : ∀ z : puncturedOpens A, (e z : S) = z) :
        Quot.mk MarkedFiniteTypeRS.Equiv
          (⟨LZBridge.puncturedRS (LZBridge.closedRS S) B hg (congrArg Finset.card hB),
            e, he⟩ : MarkedFiniteTypeRS (puncturedOpens A) g A.card 0) =
          finiteTypeBaseClass hg A := by
      subst B
      have hId : e = Homeomorph.refl _ := Homeomorph.ext fun x => Subtype.ext (hE x)
      subst e
      rfl
    exact h _ (base_markImage_eq A) ((MarkedStructure.base S).puncturedMarking A)
      ((MarkedStructure.base S).isQCRS_puncturedMarking A) fun _ => rfl
  apply Teich.eq_of_dist_eq_zero hg hex
  exact (Teich.dist_eq_teichDistanceFT hg hex o (baseMarkedPoint A)).trans
    (ho ▸ hBase ▸ ft_teichDistanceFT_self (finiteTypeBaseClass hg A))

end TranscendentalThurston


