module

public import Thurston.Proof.ChallengeQuadraticInverse
public import Thurston.Teichmuller.QuadDiffAreaCoordinates

@[expose] public section

open Set Function Topology TopologicalSpace Thurston LiZhongQC
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace TranscendentalThurston

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [SecondCountableTopology X] [CompactSpace X] (V : Opens X) [Nonempty V]

/-- Each coefficient after expressing it in an ambient chart is an
evaluation of a native coefficient times a fixed Jacobian factor. -/
theorem continuous_ambientDifferential :
    Continuous (ambientDifferential V : (V → ℂ → ℂ) → (X → ℂ → ℂ)) := by
  apply continuous_pi
  intro a
  apply continuous_pi
  intro z
  by_cases hz : z ∈ differentialChartDomain V a
  · let e := differentialInverseChart V a
    have h : (fun q : V → ℂ → ℂ => ambientDifferential V q a z) =
        fun q => q (e z) (pbLocal e z z) * deriv (pbLocal e z) z ^ 2 := by
      funext q
      exact indicator_of_mem hz _
    rw [h]
    have hOuter : Continuous (fun v : ℂ → ℂ => v (pbLocal e z z)) := continuous_apply _
    have hInner : Continuous (fun q : V → ℂ → ℂ => q (e z)) := continuous_apply _
    exact (hOuter.comp hInner).mul continuous_const
  · have h : (fun q : V → ℂ → ℂ => ambientDifferential V q a z) = 0 := by
      funext q
      exact indicator_of_notMem hz _
    rw [h]
    exact continuous_const

/-- Express an integrable differential on the open surface in the ambient charts. -/
def toAmbientFiniteQD
    (q : {q : V → ℂ → ℂ // IsHolQuadDiff q ∧ quadDiffNorm q ≠ ⊤}) :
    IntegrableQuadraticDifferential (⟨X⟩ : ConformalSurface) V.carrierᶜ :=
  ⟨ambientDifferential V q.1, by
    change IsHolomorphicDifferential 2 V.carrierᶜᶜ (ambientDifferential V q.1) ∧
      ∃ a ≠ (⊤ : ℝ≥0∞), HasQuadraticArea V.carrierᶜᶜ (ambientDifferential V q.1) a
    rw [compl_compl]
    exact ⟨isHolomorphicDifferential_ambient V q.2.1, quadDiffNorm q.1, q.2.2, hasQuadraticArea_ambient q.2.1⟩⟩

/-- Express an integrable differential from ambient charts on the open surface. -/
def fromAmbientFiniteQD
    (q : IntegrableQuadraticDifferential (⟨X⟩ : ConformalSurface) V.carrierᶜ) :
    {q : V → ℂ → ℂ // IsHolQuadDiff q ∧ quadDiffNorm q ≠ ⊤} :=
  ⟨restrictDifferential V q.1, by
    have h : IsHolomorphicDifferential 2 V.carrier q.1 := by
      simpa only [compl_compl] using q.2.1
    obtain ⟨a, ha, hArea⟩ := q.2.2
    have hArea' : HasQuadraticArea V.carrier q.1 a := by simpa only [compl_compl] using hArea
    exact ⟨isHolQuadDiff_restrictDifferential V h,
      (quadDiffNorm_restrictDifferential V h hArea').trans_ne ha⟩⟩

/-- Change between the native finite-area quadratic differentials and
the challenge's chart coefficients, with equality of their areas. -/
def quadraticDifferentialCoordinates :
    {q : V → ℂ → ℂ // IsHolQuadDiff q ∧ quadDiffNorm q ≠ ⊤} ≃ₜ
      IntegrableQuadraticDifferential (⟨X⟩ : ConformalSurface) (V.carrier)ᶜ where
  toFun := toAmbientFiniteQD V
  invFun := fromAmbientFiniteQD V
  left_inv q := Subtype.ext (restrict_ambientDifferential V q.2.1)
  right_inv q := Subtype.ext (ambient_restrictDifferential V (by simpa only [compl_compl] using q.2.1))
  continuous_toFun := ((continuous_ambientDifferential V).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    refine (Continuous.subtype_mk (f := fun q : IntegrableQuadraticDifferential
      (⟨X⟩ : ConformalSurface) (V.carrier)ᶜ => restrictDifferential V q.1) ?_ _)
    apply continuous_pi
    intro a
    apply continuous_pi
    intro z
    by_cases hz : z ∈ (chartAt ℂ a).target
    · change Continuous (fun q : IntegrableQuadraticDifferential
        (⟨X⟩ : ConformalSurface) (V.carrier)ᶜ => (chartAt ℂ a).target.indicator (q.1 a) z)
      simp_rw [indicator_of_mem hz]
      exact (continuous_apply z).comp ((continuous_apply (a : X)).comp continuous_subtype_val)
    · change Continuous (fun q : IntegrableQuadraticDifferential
        (⟨X⟩ : ConformalSurface) (V.carrier)ᶜ => (chartAt ℂ a).target.indicator (q.1 a) z)
      simp_rw [indicator_of_notMem hz]
      exact continuous_const

/-- The coordinate expression of a linear family of admissible
differentials varies continuously in its finite real parameter space. -/
theorem continuous_admissibleQD_evaluation
    {Z : Type*} [TopologicalSpace Z] [ChartedSpace ℂ Z]
    {g n m d : ℕ} {F : FiniteTypeStructure Z g n m}
    (e : admissibleQDInterior F ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
    Continuous (fun v : EuclideanSpace ℝ (Fin d) => (e.symm v).1) := by
  apply continuous_pi
  intro a
  apply continuous_pi
  intro z
  let L : admissibleQDInterior F →ₗ[ℝ] ℂ :=
    { toFun q := q.1 a z
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact (L.comp e.symm.toLinearMap).continuous_of_finiteDimensional

end TranscendentalThurston


