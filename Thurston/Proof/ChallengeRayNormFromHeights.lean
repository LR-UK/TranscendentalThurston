module

public import Thurston.Proof.ChallengeHeightTransport

@[expose] public section

open Set Function Topology MeasureTheory Thurston Thurston.TeichM LiZhongQC
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section
namespace TranscendentalThurston

universe u
variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S}

local notation "P" => surfacePredicates

/-- Area of the normalized terminal differential and the exact height
scaling give norm decay for its original vertical foliation. -/
theorem foliationNormSq_decay_of_actual_stretch
    {O : MarkedSurface P S} (G : MeasuredFoliationGeometry P (A : Set S) O)
    (m₀ m : MarkedStructure S) {t : ℝ} (ht : 0 ≤ t)
    {q : puncturedOpens (m₀.markImage A) → ℂ → ℂ}
    {r : puncturedOpens (m.markImage A) → ℂ → ℂ}
    (hT : IsTeichmullerMap ((m₀.puncturedMarking A).symm.trans (m.puncturedMarking A)) q r
      (teichRayParameter t))
    (hUnit : quadDiffNorm q = 1)
    (h₀ : HasSimultaneousHeightApproximation P (A : Set S) (publicMarkedStructure m₀))
    (h₁ : HasSimultaneousHeightApproximation P (A : Set S) (publicMarkedStructure m))
    (hFin : quadDiffNorm q ≠ ⊤ := hUnit.trans_ne ENNReal.one_ne_top) :
    foliationNormSq P (publicMarkedStructure m)
      ((G.hubbardMasur (publicMarkedStructure m₀)).choose
        (toPublicMarkedDifferential m₀ q hT.initial hFin)).1 =
      ENNReal.ofReal (Real.exp (-2 * t)) := by
  let V := puncturedOpens (m₀.markImage A)
  let W := puncturedOpens (m.markImage A)
  let X₀ := publicMarkedStructure m₀
  let X₁ := publicMarkedStructure m
  let r₁ : W → ℂ → ℂ := ((Real.exp (-(2 * t))) : ℂ) • r
  letI : SecondCountableTopology V := (m₀.puncturedMarking A).symm.secondCountableTopology
  letI : SecondCountableTopology W := (m.puncturedMarking A).symm.secondCountableTopology
  letI : MeasurableSpace V := borel V
  letI : BorelSpace V := ⟨rfl⟩
  letI : MeasurableSpace W := borel W
  letI : BorelSpace W := ⟨rfl⟩
  have hr : IsHolQuadDiff r₁ := (holQuadDiffSubmodule W).smul_mem _ hT.terminal
  have hrUnit : quadDiffNorm r₁ = 1 :=
    (quadDiffNorm_normalised_teichmuller hT (stretch_teichRayParameter ht)).trans hUnit
  let Q₀ := toPublicMarkedDifferential m₀ q hT.initial hFin
  let Q₁ := toPublicMarkedDifferential m r₁ hr (hrUnit.trans_ne ENNReal.one_ne_top)
  let F₀ := (G.hubbardMasur X₀).choose Q₀
  let F₁ := (G.hubbardMasur X₁).choose Q₁
  letI : SecondCountableTopology m.carrier := m.marking.symm.secondCountableTopology
  have hArea := ((G.hubbardMasur X₁).choose_spec Q₁).1
  change HasQuadraticArea (m.marking '' (A : Set S))ᶜ
    (ambientDifferential (X := m.carrier) W r₁) (foliationNormSq P X₁ F₁.1) at hArea
  rw [← puncturedMarkingCarrier m] at hArea
  have hR := quadDiffNorm_restrictDifferential W (isHolomorphicDifferential_ambient W hr) hArea
  rw [restrict_ambientDifferential W hr] at hR
  have hNorm₁ : foliationNormSq P X₁ F₁.1 = 1 := hR.symm.trans hrUnit
  let k := ENNReal.ofReal (Real.exp t)
  have hCoords (β : CurveClass P (A : Set S)) : F₁.1 β = k * F₀.1 β := by
    obtain ⟨c, hc⟩ := Quotient.mk_surjective (curveClassEquiv A β)
    have hb : β = (curveClassEquiv A).symm (Quotient.mk _ c) :=
      ((curveClassEquiv A).symm_apply_apply β).symm.trans (congrArg (curveClassEquiv A).symm hc.symm)
    have hQ₀ := ((G.hubbardMasur X₀).choose_spec Q₀).2 β
    have hQ₁ := ((G.hubbardMasur X₁).choose_spec Q₁).2 β
    change F₀.1 β = ENNReal.ofReal (horizontalHeight X₀ Q₀.1 β) at hQ₀
    change F₁.1 β = ENNReal.ofReal (horizontalHeight X₁ Q₁.1 β) at hQ₁
    rw [hQ₀, hQ₁, hb]
    have he := horizontalHeight_stretch_eq m₀ m ht hT hFin h₀ h₁ c
    change horizontalHeight X₁ Q₁.1 _ = Real.exp t * horizontalHeight X₀ Q₀.1 _ at he
    rw [he, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  have hScale : foliationNormSq P X₁ F₁.1 = k ^ 2 * foliationNormSq P X₁ F₀.1 := by
    unfold foliationNormSq
    rw [ENNReal.mul_iSup]
    apply iSup_congr
    intro β
    rw [hCoords]
    ring
  have hK : k ^ 2 = ENNReal.ofReal (Real.exp (2 * t)) := by
    dsimp only [k]
    rw [pow_two, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, two_mul]
  let a := ENNReal.ofReal (Real.exp (-2 * t))
  have ha : a * k ^ 2 = 1 := by
    dsimp only [a]
    rw [hK, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    have ht' : -2 * t + 2 * t = 0 := by ring
    rw [ht', Real.exp_zero, ENNReal.ofReal_one]
  change foliationNormSq P X₁ F₀.1 = a
  calc
    _ = (a * k ^ 2) * foliationNormSq P X₁ F₀.1 := by rw [ha, one_mul]
    _ = a * foliationNormSq P X₁ F₁.1 := by rw [mul_assoc, ← hScale]
    _ = a := by rw [hNorm₁, mul_one]

variable {g : ℕ} (hg : HasGenus S g) (hex : ¬ IsExceptionalType g A.card 0)

local notation "D" => admissibleQDInterior (LZBridge.baseStructure S A hg)
local notation "R" => EuclideanSpace ℝ (Fin (Module.finrank ℝ D))
local notation "M₀" => MarkedStructure.base S
local notation "O" => publicMarkedStructure (MarkedStructure.base S)

/-- The normalized vertical foliation has its prescribed decay on an
actual marked Teichmüller segment. -/
theorem publicVertical_norm_on_teichMap
    (G : MeasuredFoliationGeometry surfacePredicates (A : Set S) O)
    (hSim : ∀ m : MarkedStructure S,
      HasSimultaneousHeightApproximation surfacePredicates (A : Set S) (publicMarkedStructure m))
    (e : D ≃ₗ[ℝ] R) (v : R) (hUnit : quadDiffNorm (e.symm v).1 = 1)
    (x : TeichM S A hg hex) (t : ℝ) (ht : 0 < t)
    (B : MarkedFiniteTypeRS (puncturedOpens A) g A.card 0)
    (f : puncturedOpens A ≃ₜ B.X.carrier) (r : B.X.carrier → ℂ → ℂ)
    (hB : Quot.mk _ B = toLZTeich hg x)
    (hRel : (B.marking : C(puncturedOpens A, B.X.carrier)).Homotopic f)
    (hMap : IsTeichmullerMap f (e.symm v).1 r (teichRayParameter t)) :
    foliationNorm hg hex x (publicNativeFoliationEquiv A
      ((G.hubbardMasur O).choose (publicBaseDifferential hg hex e v))) = Real.exp (-t) := by
  obtain ⟨m, j, hm, hj, hMark⟩ :=
    exists_exact_compact_marked_representative_of_homotopic_marking hg hex x B hB f hMap.qc hRel
  obtain ⟨r', hr'⟩ := utm_x_teichmullerMap_trans hMap hj
  have he : f.trans j = m.puncturedMarking A := Homeomorph.ext hMark
  have hT := base_markedTeichMap (he ▸ hr')
  let qPub := publicBaseDifferential hg hex e v
  have hF := foliationNormSq_decay_of_actual_stretch G M₀ m ht.le hT
    ((base_markedQD_norm _).trans hUnit) (hSim M₀) (hSim m)
  change foliationNormSq P (publicMarkedStructure m) ((G.hubbardMasur O).choose qPub).1 =
    ENNReal.ofReal (Real.exp (-2 * t)) at hF
  rw [← hm]
  change Real.sqrt (normSq m (foliationCoordinates A ((G.hubbardMasur O).choose qPub).1)).toReal = _
  rw [← foliationNormSq_eq_native, hF, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  have hExp : Real.exp (-2 * t) = Real.exp (-t) ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [hExp, Real.sqrt_sq (Real.exp_nonneg _)]

end TranscendentalThurston
