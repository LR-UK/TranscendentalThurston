module

public import Thurston.Proof.ChallengeACFlatVariations
public import Thurston.Foliation.AnnularCalibration
public import Thurston.Cylinder.TestingClass

@[expose] public section

open Set Function Filter Topology TopologicalSpace MeasureTheory Thurston LiZhongQC
open scoped ENNReal NNReal Manifold ContDiff Interval unitInterval

noncomputable section
namespace TranscendentalThurston

universe u
variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  {A : Finset S} {O : MarkedSurface surfacePredicates S}

/-- Rotating the starting point of a parametrised circle preserves
its free homotopy class. -/
theorem homotopic_rotated_circle {Y : Type*} [TopologicalSpace Y]
    (γ : C(Circle, Y)) (θ : ℝ) :
    ∃ γ' : C(Circle, Y), γ'.Homotopic γ ∧
      ∀ t : ℝ, γ' (Circle.exp t) = γ (Circle.exp (t + θ)) := by
  let γ' : C(Circle, Y) := ⟨fun z => γ (z * Circle.exp θ),
    γ.continuous.comp (continuous_id.mul continuous_const)⟩
  have hC : Continuous (fun p : I × Circle => γ (p.2 * Circle.exp ((p.1 : ℝ) * θ))) :=
    γ.continuous.comp (continuous_snd.mul (Circle.exp.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).mul continuous_const)))
  have hHom : γ.Homotopic γ' := by
    refine ⟨⟨⟨_, hC⟩, ?_, ?_⟩⟩
    · intro z
      change γ (z * Circle.exp ((0 : ℝ) * θ)) = γ z
      rw [zero_mul, Circle.exp_zero, mul_one]
    · intro z
      change γ (z * Circle.exp ((1 : ℝ) * θ)) = γ (z * Circle.exp θ)
      rw [one_mul]
  exact ⟨γ', hHom.symm, fun t => congrArg γ (Circle.exp_add t θ).symm⟩

/-- The Hubbard–Masur differential realising a measured foliation
calibrates the transverse length of every absolutely continuous annulus core. -/
theorem annularFoliationRealisation_of_hubbardMasur
    (G : MeasuredFoliationGeometry surfacePredicates (A : Set S) O)
    (F : MeasuredFoliation surfacePredicates O (A : Set S)) (m : MarkedStructure S) :
    Nonempty (AnnularFoliationRealisation (foliationCoordinates A F.1) m) := by
  let e := (G.hubbardMasur (publicMarkedStructure m)).choose
  let Q := e.symm F
  let q := restrictDifferential (puncturedOpens (m.markImage A)) Q.1
  have hF : e Q = F := e.apply_symm_apply F
  let V := puncturedOpens (m.markImage A)
  have hQ : IsHolomorphicDifferential 2 V.carrier Q.1 := by
    have h := Q.property.1
    change IsHolomorphicDifferential 2 (m.marking '' (A : Set S))ᶜ Q.1 at h
    simpa only [V, puncturedMarkingCarrier m] using h
  letI : SecondCountableTopology m.carrier := m.marking.symm.secondCountableTopology
  have hA := ((G.hubbardMasur (publicMarkedStructure m)).choose_spec Q).1
  change HasQuadraticArea (m.marking '' (A : Set S))ᶜ Q.1
    (foliationNormSq surfacePredicates (publicMarkedStructure m) (e Q).1) at hA
  rw [hF, foliationNormSq_eq_native, ← puncturedMarkingCarrier m] at hA
  refine ⟨⟨q, isHolQuadDiff_restrictDifferential V hQ, quadDiffNorm_restrictDifferential V hQ hA, ?_⟩⟩
  intro n c D hD s hs
  dsimp only
  intro hAC
  let T := (n.puncturedMarking A).symm.trans (m.puncturedMarking A)
  let Γ (θ : ℝ) := T (D.e (Complex.exp ((s : ℂ) + (θ : ℂ) * Complex.I)))
  have hr : D.r₁ < Real.exp s ∧ Real.exp s < D.r₂ :=
    ⟨(Real.log_lt_iff_lt_exp D.pos).1 hs.1,
      (Real.lt_log_iff_exp_lt (D.pos.trans D.lt)).1 hs.2⟩
  have hΓ : Continuous Γ := by
    change Continuous (fun θ : ℝ => T (D.e (Complex.exp ((s : ℂ) + (θ : ℂ) * Complex.I))))
    simp_rw [← D.radialLoop_circleExp s _ hr]
    exact T.continuous.comp ((D.radialLoop _ hr).continuous.comp Circle.exp.continuous)
  obtain ⟨γ₀, -, -, hCls, hRead⟩ :=
    exists_inverseMarked_radialLoop m n c.essential c.nonperipheral D hD hr
  obtain ⟨γ, hγ, hRot⟩ := homotopic_rotated_circle γ₀ (-Real.pi)
  have hγClass : UnorientedHomotopic γ ((m.puncturedMarking A : C(_, _)).comp c.loop) :=
    (show UnorientedHomotopic γ γ₀ from Or.inl hγ).trans hCls
  have hab : -Real.pi < Real.pi := by linarith [Real.pi_pos]
  have hPar (t : I) :
      γ (Circle.exp (2 * Real.pi * t)) = Γ ((Real.pi - (-Real.pi)) * t + (-Real.pi)) := by
    rw [hRot, show 2 * Real.pi * (t : ℝ) + -Real.pi =
      (Real.pi - -Real.pi) * (t : ℝ) + -Real.pi by ring]
    apply Subtype.ext
    exact hRead _
  let L := transverseLogCircleLength q (T ∘ D.e) s
  have hBound (ε : ℝ) (hε : 0 < ε) : foliationCoordinates A F.1 (Quotient.mk _ c) ≤
      L + ENNReal.ofReal ε := by
    obtain ⟨h, v, hSmooth, hL⟩ :=
      exists_flatVariations_le_transverseLength m Q.1 Q.property.1 c Γ hΓ γ hγClass hab hPar hAC hε
    let H := {h : ℝ | ∃ v, HasFlatVariations surfacePredicates (publicMarkedStructure m) (A : Set S)
      Q.1 ((curveClassEquiv A).symm (Quotient.mk _ c)) h v}
    have hInf : foliationCoordinates A F.1 (Quotient.mk _ c) ≤ ENNReal.ofReal h := by
      rw [← hF]
      have he := nativeFoliationCoordinates_height G m Q (Quotient.mk _ c)
      refine le_of_eq_of_le he ?_
      apply ENNReal.ofReal_le_ofReal
      exact csInf_le ⟨0, fun _ ⟨_, hw⟩ => hw.horizontal_nonneg⟩ (show h ∈ H from ⟨v, hSmooth⟩)
    refine hInf.trans (hL.trans_eq ?_)
    congr 1
    unfold L transverseLogCircleLength
    rw [setLIntegral_congr Ioo_ae_eq_Ioc]
    rfl
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hE : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have he : Tendsto (fun n => L + ENNReal.ofReal (ε n)) atTop (𝓝 L) := by
    have h := (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp hE
    simpa only [Function.comp_apply, ENNReal.ofReal_zero, add_zero] using tendsto_const_nhds.add h
  exact ge_of_tendsto' he (fun n => hBound (ε n) (by dsimp [ε]; positivity))

end TranscendentalThurston

#print axioms TranscendentalThurston.annularFoliationRealisation_of_hubbardMasur