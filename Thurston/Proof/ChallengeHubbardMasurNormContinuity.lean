module

public import Thurston.Proof.ChallengeFoliationDimension
public import Thurston.Proof.ChallengeIntersectionNormBound

@[expose] public section

open Set Function Topology TopologicalSpace Thurston LiZhongQC
open scoped ENNReal Manifold ContDiff

noncomputable section
namespace TranscendentalThurston

universe u
variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  {A : Finset S} {g : ℕ} {O : MarkedSurface surfacePredicates S}

local notation "P" => surfacePredicates

/-- Hubbard–Masur identifies the foliation norm on a marked surface with
the continuous quadratic area in finite-dimensional coordinates. -/
theorem continuous_foliationNormSq_of_hubbardMasur
    (G : MeasuredFoliationGeometry P (A : Set S) O) (m : MarkedStructure S)
    (hg : HasGenus S g) (hex : ¬ IsExceptionalType g A.card 0) :
    Continuous (fun F : MeasuredFoliation P O (A : Set S) =>
      foliationNormSq P (publicMarkedStructure m) F.1) := by
  classical
  let X := publicMarkedStructure m
  let B := m.markImage A
  let V := puncturedOpens B
  letI : T2Space m.carrier := m.marking.t2Space
  letI : CompactSpace m.carrier := m.marking.compactSpace
  letI : ConnectedSpace m.carrier := m.marking.surjective.connectedSpace m.marking.continuous
  letI : SecondCountableTopology m.carrier := m.marking.symm.secondCountableTopology
  have hG : HasGenus m.carrier g :=
    hasGenus_of_homeomorph hg (X := LZBridge.closedRS m.carrier) m.marking
  have hCard : B.card = A.card := Finset.card_image_of_injective _ m.marking.injective
  have hEx : ¬ IsExceptionalType g B.card 0 := by rwa [hCard]
  let S₀ := LZBridge.baseStructure m.carrier B hG
  let D := admissibleQDInterior S₀
  letI : FiniteDimensional ℝ D := s82td_finiteDimensional hEx S₀
  let R := EuclideanSpace ℝ (Fin (Module.finrank ℝ D))
  let e : D ≃ₗ[ℝ] R :=
    LinearEquiv.ofFinrankEq _ _ (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm
  have hQ : ∀ d ∈ D, IsHolQuadDiff d :=
    (admissibleQDInterior_holomorphic S₀).1
  have hFin : ∀ d ∈ D, quadDiffNorm d ≠ ⊤ := fun _ hd => quadDiffNorm_ne_top_of_admissible S₀ hEx hd
  have hCoord : Continuous (fun d : D => quadDiffNorm d.1) := by
    have hL := (lipschitz_quadDiffNorm_toReal D e hQ hFin).continuous
    let E := admissibleQDInteriorHomeomorph e
    let E' : D → R := WithLp.toLp 2 ∘ E
    have hE' : Continuous E' := (PiLp.continuous_toLp 2 (fun _ : Fin (Module.finrank ℝ D) => ℝ)).comp E.continuous
    have hR := ENNReal.continuous_ofReal.comp (hL.comp hE')
    have he : (fun d : D => ENNReal.ofReal (quadDiffNorm (e.symm (E' d)).1).toReal) =
        fun d : D => quadDiffNorm d.1 := by
      funext d
      change ENNReal.ofReal (quadDiffNorm (e.symm (e d)).1).toReal = _
      rw [e.symm_apply_apply, ENNReal.ofReal_toReal (hFin _ d.2)]
    exact he ▸ hR
  let eD : D ≃ₜ {d : V → ℂ → ℂ // IsHolQuadDiff d ∧ quadDiffNorm d ≠ ⊤} :=
    { toEquiv := (Equiv.refl (V → ℂ → ℂ)).subtypeEquiv fun d => by
        exact ⟨fun hd => ⟨hQ d hd, hFin d hd⟩, fun hd =>
          admissibleQDInterior_of_finite_area B hG hd.1 hd.2⟩
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }
  have hMark : X.marking '' (A : Set S) = V.carrierᶜ := by
    change m.marking '' (A : Set S) = V.carrierᶜ
    rw [puncturedMarkingCarrier m, compl_compl]
  have hAmbient (E : Set m.carrier) (hE : E = V.carrierᶜ) :
      ∃ C : {q : V → ℂ → ℂ // IsHolQuadDiff q ∧ quadDiffNorm q ≠ ⊤} ≃ₜ
          IntegrableQuadraticDifferential (⟨m.carrier⟩ : ConformalSurface) E,
        ∀ d, (C.symm d).1 = restrictDifferential V d.1 := by
    subst E
    exact ⟨quadraticDifferentialCoordinates V, fun _ => rfl⟩
  obtain ⟨C, hC⟩ := hAmbient (X.marking '' (A : Set S)) hMark
  let E := (G.hubbardMasur X).choose
  let q (F : MeasuredFoliation P O (A : Set S)) := E.symm F
  let Dq := eD.symm ∘ C.symm ∘ q
  have hDq : Continuous Dq := eD.symm.continuous.comp (C.symm.continuous.comp E.symm.continuous)
  have he (F : MeasuredFoliation P O (A : Set S)) :
      quadDiffNorm (Dq F).1 = foliationNormSq P X F.1 := by
    have hdata := ((G.hubbardMasur X).choose_spec (q F)).1
    change HasQuadraticArea (X.marking '' (A : Set S))ᶜ (q F).1
      (foliationNormSq P X (E (q F)).1) at hdata
    let q₀ : m.carrier → ℂ → ℂ := (q F).1
    have hSet : (X.marking '' (A : Set S))ᶜ = V.carrier :=
      (congrArg Set.compl hMark).trans (compl_compl _)
    have hArea : HasQuadraticArea V.carrier q₀ (foliationNormSq P X F.1) := by
      rw [← hSet]
      rw [show E (q F) = F from E.apply_symm_apply F] at hdata
      exact hdata
    have hHol : IsHolomorphicDifferential 2 V.carrier q₀ := by
      rw [← hSet]
      exact (q F).2.1
    change quadDiffNorm (C.symm (q F)).1 = _
    exact (congrArg quadDiffNorm (hC (q F))).trans (quadDiffNorm_restrictDifferential V hHol hArea)
  have hEq : (fun F : MeasuredFoliation P O (A : Set S) => quadDiffNorm (Dq F).1) =
      fun F => foliationNormSq P X F.1 := funext he
  exact hEq ▸ hCoord.comp hDq

end TranscendentalThurston
