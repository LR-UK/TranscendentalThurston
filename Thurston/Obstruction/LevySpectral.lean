module

public import Thurston.Obstruction.LevyDescendants
public import Thurston.Obstruction.CylinderMatrixWeight
public import Thurston.Obstruction.GeometricMatrixFinite
public import Thurston.Obstruction.SpectralPowers

@[expose] public section

/-! # The finite stable multicurve and spectral radius from a Levy cycle -/

open Set Function SurfaceDynamics LiZhongQC Matrix
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

/-- A nonnegative matrix with a family of degree-one arrows has spectral
radius at least one. The paths can be followed for arbitrarily many steps. -/
theorem one_le_spectralRadius_of_arrows {ι τ : Type*} [Fintype ι] [DecidableEq ι]
    (T : Matrix ι ι ℝ) (hT : ∀ i j, 0 ≤ T i j)
    (e : τ → ι) (next : τ → τ) (a : τ) (hone : ∀ j, 1 ≤ T (e j) (e (next j))) :
    1 ≤ spectralRadius ℂ (T.map (↑) : Matrix ι ι ℂ) := by
  let w : ι → ℝ := fun _ => 1
  have hnonneg (k : ℕ) (i : ι) : 0 ≤ ((T ^ k).mulVec w) i := by
    induction k generalizing i with
    | zero => simp [w]
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (hT i j) (ih j)
  have hbound (k : ℕ) (j : τ) : 1 ≤ ((T ^ k).mulVec w) (e j) := by
    induction k generalizing j with
    | zero => simp [w]
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
      have hsingle : T (e j) (e (next j)) * ((T ^ k).mulVec w) (e (next j)) ≤
          ∑ i, T (e j) i * ((T ^ k).mulVec w) i :=
        Finset.single_le_sum (fun i _ => mul_nonneg (hT (e j) i) (hnonneg k i)) (Finset.mem_univ _)
      have hprod := mul_le_mul (hone j) (ih (next j)) zero_le_one (hT (e j) (e (next j)))
      exact (by simpa only [one_mul] using hprod : (1 : ℝ) ≤ _).trans hsingle
  exact one_le_spectralRadius_of_pow_mulVec_ge (T := T) w (e a) zero_lt_one (fun k => hbound k a)

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S} {f : LocalMap S}

/-- The descendants of a Levy cycle give an ordinary obstruction when
the geometric matrix entries are finite. This form accommodates entries
computed on an actual marked holomorphic pullback. -/
theorem exists_ordinary_obstruction_of_levyFamily_of_finite_entries
    (hf : Continuous f.map) (hsing : f.singularValues ⊆ (A : Set S))
    (hA : ∀ x : f.source, (x : S) ∈ (A : Set S) → f.map x ∈ (A : Set S))
    (hfinite : ∀ α β : CurveRep A,
      (∑' L : GeometricLiftsInClass hA 1 α β, ((L.1.choose.degree : ℕ) : ℝ≥0∞)⁻¹) ≠ ⊤)
    {r : ℕ} (hpack : CurveClassPackingBound A r)
    {τ : Type*} (b : τ → CurveRep A) (next : τ → τ) (a : τ) (hLevy : IsLevyFamily hA b next) :
    let Γ := cylinderDescendantClasses hA b
    let c := cylinderDescendantRep hA b
    ∃ F : Fintype Γ,
      letI : Fintype Γ := F
      letI : DecidableEq Γ := Classical.decEq Γ
      Fintype.card Γ ≤ r ∧ IsStableCurveFamily hA c ∧
        (∀ i j, thurstonMatrixExtended hA c i j ≠ ⊤) ∧
        1 ≤ spectralRadius ℂ ((thurstonMatrix hA c).map (↑) : Matrix Γ Γ ℂ) := by
  classical
  intro Γ c
  have hdisj := hLevy.descendantClasses_pairwiseDisjoint hA hf hsing
  have hΓ : Γ.Finite := finite_of_pairwise_simpleClass_int_eq_zero hpack hdisj
  letI F : Fintype Γ := hΓ.fintype
  let e (j : τ) : Γ := ⟨Quotient.mk _ (b j), b j, rfl, Or.inl ⟨j, UnorientedHomotopic.refl _⟩⟩
  have he (j : τ) : UnorientedHomotopic (b j).loop (c (e j)).loop :=
    Quotient.exact (class_cylinderDescendantRep hA b (e j)).symm
  have hT (i j : Γ) : thurstonMatrixExtended hA c i j ≠ ⊤ :=
    hfinite (c i) (c j)
  refine ⟨F, card_cylinderDescendantClasses_le hA b hpack hdisj,
    isStableCurveFamily_cylinderDescendantRep hA b hf hsing hdisj, hT, ?_⟩
  apply one_le_spectralRadius_of_arrows (thurstonMatrix hA c) (fun _ _ => ENNReal.toReal_nonneg)
    e next a
  intro j
  obtain ⟨L, hL⟩ := hLevy.2 j
  let K : GeometricLiftsInClass hA 1 (c (e j)) (b (next j)) := ⟨L.1, L.2.trans (he j)⟩
  obtain ⟨P, hP⟩ := exists_equiv_geometricLiftsInClass_targetHomotopy hA hf hsing 1 (c (e j)) (he (next j))
  have hdeg : (P K).1.choose.degree = 1 := (hP K).trans hL
  have hle : 1 ≤ thurstonMatrixExtended hA c (e j) (e (next j)) := by
    have hh := le_tsum
      (fun L : GeometricLiftsInClass hA 1 (c (e j)) (c (e (next j))) =>
        ((L.1.choose.degree : ℕ) : ℝ≥0∞)⁻¹) (P K)
    simpa [hdeg, thurstonMatrixExtended] using hh
  change 1 ≤ (thurstonMatrixExtended hA c (e j) (e (next j))).toReal
  simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono (hT _ _) hle

/-- The descendants of a Levy cycle give an ordinary obstruction for the
actual regular iterate. The classical inputs are finite-type packing and
positivity of the ordinary curve moduli. -/
theorem exists_ordinary_obstruction_of_levyFamily
    (hf : Continuous f.map) (hfd : ∀ x ∈ f.source, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f.totalize x)
    (hsing : f.singularValues ⊆ (A : Set S))
    (hA : ∀ x : f.source, (x : S) ∈ (A : Set S) → f.map x ∈ (A : Set S))
    {π : ℂ → S} (hπ : MS.IsHoloDiscCover (A : Set S) π)
    (hpos : ∀ β : CurveRep A, curveMod β.loop ≠ 0)
    {r : ℕ} (hpack : CurveClassPackingBound A r)
    {τ : Type*} (b : τ → CurveRep A) (next : τ → τ) (a : τ) (hLevy : IsLevyFamily hA b next) :
    let Γ := cylinderDescendantClasses hA b
    let c := cylinderDescendantRep hA b
    ∃ F : Fintype Γ,
      letI : Fintype Γ := F
      letI : DecidableEq Γ := Classical.decEq Γ
      Fintype.card Γ ≤ r ∧ IsStableCurveFamily hA c ∧
        1 ≤ spectralRadius ℂ ((thurstonMatrix hA c).map (↑) : Matrix Γ Γ ℂ) := by
  intro Γ c
  obtain ⟨F, hcard, hstable, -, hρ⟩ :=
    exists_ordinary_obstruction_of_levyFamily_of_finite_entries hf hsing hA
      (fun α β => (tsum_inv_degree_geometricLiftsInClass_lt_top hf hfd hsing hA hπ 1 α β (hpos β)).ne)
      hpack b next a hLevy
  exact ⟨F, hcard, hstable, hρ⟩

end Thurston
