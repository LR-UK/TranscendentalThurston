module

public import Thurston.Proof.ChallengeStretchedVariationBounds
public import Thurston.Levy.InverseTeichStretch
public import Thurston.Analysis.NormalisedTeichFlatArea

@[expose] public section

open Set Function Filter Topology MeasureTheory Thurston Thurston.TeichM LiZhongQC
open scoped Manifold ContDiff ENNReal NNReal Interval

noncomputable section
namespace TranscendentalThurston

universe u
variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S}

local notation "P" => surfacePredicates

/-- The horizontal variation infimum in a fixed marked curve class. -/
def horizontalHeight (X : MarkedSurface P S) (d : X.surface.carrier → ℂ → ℂ)
    (β : CurveClass P (A : Set S)) : ℝ :=
  sInf {h : ℝ | ∃ v, HasFlatVariations P X (A : Set S) d β h v}

/-- The vertical variation infimum in a fixed marked curve class. -/
def verticalHeight (X : MarkedSurface P S) (d : X.surface.carrier → ℂ → ℂ)
    (β : CurveClass P (A : Set S)) : ℝ :=
  sInf {v : ℝ | ∃ h, HasFlatVariations P X (A : Set S) d β h v}

private theorem horizontalHeight_neg (X : MarkedSurface P S)
    (d : X.surface.carrier → ℂ → ℂ) (β : CurveClass P (A : Set S)) :
    verticalHeight X (-d) β = horizontalHeight X d β := by
  simpa only [verticalHeight, horizontalHeight, neg_neg] using
    sInf_verticalVariation_eq_sInf_horizontalVariation_neg (-d) β

private theorem verticalVariation_nonneg
    {X : MarkedSurface P S} {q : X.surface.carrier → ℂ → ℂ}
    {β : CurveClass P (A : Set S)} {h v : ℝ}
    (hv : HasFlatVariations P X (A : Set S) q β h v) : 0 ≤ v := by
  simpa only using hv.neg.horizontal_nonneg

/-- The two variation infima satisfy the upper estimates of the local
stretch. The same approximation of the initial class may be used for both. -/
theorem stretchedVariationInfBounds
    (m₀ m : MarkedStructure S) {t : ℝ} (ht : 0 ≤ t)
    {q : puncturedOpens (m₀.markImage A) → ℂ → ℂ}
    {r : puncturedOpens (m.markImage A) → ℂ → ℂ}
    (hT : IsTeichmullerMap ((m₀.puncturedMarking A).symm.trans (m.puncturedMarking A)) q r
      (teichRayParameter t))
    (hFin : quadDiffNorm q ≠ ⊤)
    (hSim : HasSimultaneousHeightApproximation P (A : Set S) (publicMarkedStructure m₀))
    (c : CurveRep A) :
    let β := (curveClassEquiv A).symm (Quotient.mk _ c)
    let X₀ := publicMarkedStructure m₀
    let X₁ := publicMarkedStructure m
    let Q₀ := ambientDifferential (X := m₀.carrier) (puncturedOpens (m₀.markImage A)) q
    let Q₁ := ambientDifferential (X := m.carrier) (puncturedOpens (m.markImage A))
      (((Real.exp (-(2 * t))) : ℂ) • r)
    horizontalHeight X₁ Q₁ β ≤ Real.exp t * horizontalHeight X₀ Q₀ β ∧
      verticalHeight X₁ Q₁ β ≤ Real.exp (-t) * verticalHeight X₀ Q₀ β := by
  dsimp only
  let β := (curveClassEquiv A).symm (Quotient.mk _ c)
  let X₀ := publicMarkedStructure m₀
  let X₁ := publicMarkedStructure m
  let Q₀ := toPublicMarkedDifferential m₀ q hT.initial hFin
  let Q₁ := ambientDifferential (X := m.carrier) (puncturedOpens (m.markImage A))
    (((Real.exp (-(2 * t))) : ℂ) • r)
  let H (X) (d : X.surface.carrier → ℂ → ℂ) := {h : ℝ | ∃ v, HasFlatVariations P X (A : Set S) d β h v}
  let J (X) (d : X.surface.carrier → ℂ → ℂ) := {v : ℝ | ∃ h, HasFlatVariations P X (A : Set S) d β h v}
  have hH (X) (d : X.surface.carrier → ℂ → ℂ) : BddBelow (H X d) :=
    ⟨0, fun _ ⟨_, hv⟩ => hv.horizontal_nonneg⟩
  have hJ (X) (d : X.surface.carrier → ℂ → ℂ) : BddBelow (J X d) :=
    ⟨0, fun _ ⟨_, hv⟩ => verticalVariation_nonneg hv⟩
  change sInf (H X₁ Q₁) ≤ Real.exp t * sInf (H X₀ Q₀.1) ∧
    sInf (J X₁ Q₁) ≤ Real.exp (-t) * sInf (J X₀ Q₀.1)
  have hBound (ε : ℝ) (hε : 0 < ε) :
      sInf (H X₁ Q₁) ≤ Real.exp t * sInf (H X₀ Q₀.1) + ε ∧
      sInf (J X₁ Q₁) ≤ Real.exp (-(t : ℝ)) * sInf (J X₀ Q₀.1) + ε := by
    let δ := ε / (2 * (Real.exp t + Real.exp (-(t : ℝ)) + 1))
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hδ₁ : δ * (2 * (Real.exp t + Real.exp (-(t : ℝ)) + 1)) = ε :=
      div_mul_cancel₀ _ (by positivity)
    obtain ⟨h, v, hVar, hh, hv⟩ := hSim Q₀ β δ hδ
    obtain ⟨⟨h', v', hVar', hH'⟩, ⟨h'', v'', hVar'', hJ'⟩⟩ :=
      exists_stretched_flatVariations_bounds m₀ m ht hT c hVar hδ
    have hHle : sInf (H X₁ Q₁) ≤ h' := csInf_le (hH X₁ Q₁) (show h' ∈ H X₁ Q₁ from ⟨v', hVar'⟩)
    have hJle : sInf (J X₁ Q₁) ≤ v'' := csInf_le (hJ X₁ Q₁) (show v'' ∈ J X₁ Q₁ from ⟨h'', hVar''⟩)
    change h < sInf (H X₀ Q₀.1) + δ at hh
    change v < sInf (J X₀ Q₀.1) + δ at hv
    have hScale₀ : (Real.exp (t : ℝ) + 1) * δ ≤ ε := by
      calc
        _ ≤ (2 * (Real.exp (t : ℝ) + Real.exp (-(t : ℝ)) + 1)) * δ :=
          mul_le_mul_of_nonneg_right (by linarith [Real.exp_nonneg (t : ℝ), Real.exp_nonneg (-(t : ℝ))]) hδ.le
        _ = ε := (mul_comm _ _).trans hδ₁
    have hScale₁ : (Real.exp (-(t : ℝ)) + 1) * δ ≤ ε := by
      calc
        _ ≤ (2 * (Real.exp (t : ℝ) + Real.exp (-(t : ℝ)) + 1)) * δ :=
          mul_le_mul_of_nonneg_right (by linarith [Real.exp_nonneg (t : ℝ), Real.exp_nonneg (-(t : ℝ))]) hδ.le
        _ = ε := (mul_comm _ _).trans hδ₁
    constructor
    · calc
        sInf (H X₁ Q₁) ≤ h' := hHle
        _ ≤ Real.exp t * h + δ := hH'
        _ ≤ Real.exp t * (sInf (H X₀ Q₀.1) + δ) + δ :=
          add_le_add_left (mul_le_mul_of_nonneg_left hh.le (Real.exp_nonneg _)) _
        _ = Real.exp t * sInf (H X₀ Q₀.1) + (Real.exp t + 1) * δ := by ring
        _ ≤ _ := add_le_add_right hScale₀ _
    · calc
        sInf (J X₁ Q₁) ≤ v'' := hJle
        _ ≤ Real.exp (-(t : ℝ)) * v + δ := hJ'
        _ ≤ Real.exp (-(t : ℝ)) * (sInf (J X₀ Q₀.1) + δ) + δ :=
          add_le_add_left (mul_le_mul_of_nonneg_left hv.le (Real.exp_nonneg _)) _
        _ = Real.exp (-(t : ℝ)) * sInf (J X₀ Q₀.1) + (Real.exp (-(t : ℝ)) + 1) * δ := by ring
        _ ≤ _ := add_le_add_right hScale₁ _
  exact ⟨le_of_forall_pos_le_add fun ε hε => (hBound ε hε).1,
    le_of_forall_pos_le_add fun ε hε => (hBound ε hε).2⟩


/-- The horizontal height scales exactly under an actual marked
Teichmüller map. Apply the vertical upper estimate to the inverse
map with the differential rotated by a quarter turn. -/
theorem horizontalHeight_stretch_eq
    (m₀ m : MarkedStructure S) {t : ℝ} (ht : 0 ≤ t)
    {q : puncturedOpens (m₀.markImage A) → ℂ → ℂ}
    {r : puncturedOpens (m.markImage A) → ℂ → ℂ}
    (hT : IsTeichmullerMap ((m₀.puncturedMarking A).symm.trans (m.puncturedMarking A)) q r
      (teichRayParameter t))
    (hFin : quadDiffNorm q ≠ ⊤)
    (h₀ : HasSimultaneousHeightApproximation P (A : Set S) (publicMarkedStructure m₀))
    (h₁ : HasSimultaneousHeightApproximation P (A : Set S) (publicMarkedStructure m))
    (c : CurveRep A) :
    let β := (curveClassEquiv A).symm (Quotient.mk _ c)
    let Q₀ := ambientDifferential (X := m₀.carrier) (puncturedOpens (m₀.markImage A)) q
    let Q₁ := ambientDifferential (X := m.carrier) (puncturedOpens (m.markImage A))
      (((Real.exp (-(2 * t))) : ℂ) • r)
    horizontalHeight (publicMarkedStructure m) Q₁ β =
      Real.exp t * horizontalHeight (publicMarkedStructure m₀) Q₀ β := by
  dsimp only
  apply le_antisymm (stretchedVariationInfBounds m₀ m ht hT hFin h₀ c).1
  let V := puncturedOpens (m₀.markImage A)
  let W := puncturedOpens (m.markImage A)
  let a : ℝ := Real.exp (-(2 * t))
  let b : ℝ := Real.exp (2 * t)
  let r₁ : W → ℂ → ℂ := (a : ℂ) • r
  have hab : a * b = 1 := by
    dsimp [a, b]
    rw [← Real.exp_add]
    simp
  have hRfin : quadDiffNorm r₁ ≠ ⊤ := by
    letI : SecondCountableTopology V := (m₀.puncturedMarking A).symm.secondCountableTopology
    letI : SecondCountableTopology W := (m.puncturedMarking A).symm.secondCountableTopology
    letI : MeasurableSpace V := borel V
    letI : BorelSpace V := ⟨rfl⟩
    letI : MeasurableSpace W := borel W
    letI : BorelSpace W := ⟨rfl⟩
    exact (quadDiffNorm_normalised_teichmuller hT (stretch_teichRayParameter ht)).trans_ne hFin
  have hi := IsTeichmullerMap.inverse_rotated hT
  dsimp only at hi
  rw [stretch_teichRayParameter ht] at hi
  have hInv :
      IsTeichmullerMap ((m.puncturedMarking A).symm.trans (m₀.puncturedMarking A))
        (-r₁) (((a : ℂ) * ((b : ℂ) * Complex.I) ^ 2) • q) (teichRayParameter t) := by
    have h := s29_e12_teichMap_smul hi (Real.exp_pos (-(2 * t)))
    have hHome : ((m₀.puncturedMarking A).symm.trans (m.puncturedMarking A)).symm =
        (m.puncturedMarking A).symm.trans (m₀.puncturedMarking A) := Homeomorph.ext fun _ => rfl
    rw [hHome] at h
    simpa only [ Complex.I_sq, neg_one_smul, smul_neg, smul_smul, a, b, r₁] using h
  have hC : (a : ℂ) * ((a : ℂ) * ((b : ℂ) * Complex.I) ^ 2) = -1 := by
    have h : (a : ℂ) * (b : ℂ) = 1 := by exact_mod_cast hab
    rw [mul_pow, Complex.I_sq]
    calc
      _ = -(((a : ℂ) * (b : ℂ)) ^ 2) := by ring
      _ = -1 := by simp [h]
  have hRev := (stretchedVariationInfBounds m m₀ ht hInv
    ((quadDiffNorm_neg r₁).trans_ne hRfin) h₁ c).2
  change verticalHeight (publicMarkedStructure m₀)
    (ambientDifferential (X := m₀.carrier) V ((a : ℂ) • (((a : ℂ) * ((b : ℂ) * Complex.I) ^ 2) • q))) _ ≤
    Real.exp (-t) * verticalHeight (publicMarkedStructure m) (ambientDifferential (X := m.carrier) W (-r₁)) _ at hRev
  rw [smul_smul, hC, neg_one_smul, ambientDifferential_neg, ambientDifferential_neg] at hRev
  let X₀ := publicMarkedStructure m₀
  let X₁ := publicMarkedStructure m
  let β := (curveClassEquiv A).symm (Quotient.mk _ c)
  let d₀ : X₀.surface.carrier → ℂ → ℂ := ambientDifferential (X := m₀.carrier) V q
  let d₁ : X₁.surface.carrier → ℂ → ℂ := ambientDifferential (X := m.carrier) W r₁
  change verticalHeight X₀ (-d₀) β ≤ Real.exp (-t) * verticalHeight X₁ (-d₁) β at hRev
  rw [horizontalHeight_neg X₀ d₀ β, horizontalHeight_neg X₁ d₁ β] at hRev
  have hExp : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc
    _ ≤ Real.exp t * (Real.exp (-t) * horizontalHeight (publicMarkedStructure m) (ambientDifferential (X := m.carrier) W r₁) _) :=
      mul_le_mul_of_nonneg_left hRev (Real.exp_nonneg _)
    _ = _ := by rw [← mul_assoc, hExp, one_mul]

end TranscendentalThurston
