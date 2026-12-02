module

public import Thurston.Proof.ChallengeQuadraticCoordinates
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

open Set Function Topology LiZhongQC
open scoped Manifold ContDiff ENNReal

noncomputable section
namespace TranscendentalThurston

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  {g n m d : ℕ} {F : FiniteTypeStructure X g n m}

/-- A finite-dimensional family of admissible differentials has the
usual Euclidean topology in its pointwise coefficients. -/
def admissibleQDInteriorHomeomorph
    (e : admissibleQDInterior F ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
    admissibleQDInterior F ≃ₜ (Fin d → ℝ) := by
  let D := admissibleQDInterior F
  let R := EuclideanSpace ℝ (Fin d)
  letI : FiniteDimensional ℝ D := e.symm.finiteDimensional
  let eval (x : X) (z : ℂ) : D →ₗ[ℝ] ℂ :=
    { toFun q := q.1 x z
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let L (i : X × ℂ × Bool) : D →ₗ[ℝ] ℝ :=
    (if i.2.2 then Complex.imCLM.toLinearMap else Complex.reCLM.toLinearMap).comp (eval i.1 i.2.1)
  have hSep : (⨅ i, LinearMap.ker (L i)) = ⊥ := by
    refine le_antisymm ?_ bot_le
    intro q hq
    apply (Submodule.mem_bot ℝ).2
    apply Subtype.ext
    funext x z
    have hRe := LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hq (x, z, false))
    have hIm := LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hq (x, z, true))
    apply Complex.ext
    · exact hRe
    · exact hIm
  have hLinear (K : D →ₗ[ℝ] ℝ) : Continuous K := by
    have hMem := FiniteDimensional.mem_span_of_iInf_ker_le_ker
      (K := K) (L := L) (by rw [hSep]; exact bot_le)
    refine Submodule.span_induction (p := fun (K : D →ₗ[ℝ] ℝ) _ => Continuous (fun q => K q)) ?_ ?_ ?_ ?_ hMem
    · rintro _ ⟨i, rfl⟩
      have hEval : Continuous (eval i.1 i.2.1) :=
        (continuous_apply i.2.1).comp ((continuous_apply i.1).comp continuous_subtype_val)
      cases hi : i.2.2
      · change Continuous (fun q => (if i.2.2 then Complex.imCLM.toLinearMap else Complex.reCLM.toLinearMap)
            (eval i.1 i.2.1 q))
        simpa [hi, Function.comp_def] using (Complex.continuous_re.comp hEval)
      · change Continuous (fun q => (if i.2.2 then Complex.imCLM.toLinearMap else Complex.reCLM.toLinearMap)
            (eval i.1 i.2.1 q))
        simpa [hi, Function.comp_def] using (Complex.continuous_im.comp hEval)
    · exact continuous_const
    · intro L₁ L₂ _ _ h₁ h₂
      exact h₁.add h₂
    · intro a L _ h
      exact Continuous.const_smul h a
  let e' : D ≃ (Fin d → ℝ) := e.toEquiv.trans (WithLp.equiv 2 _)
  refine
    { toEquiv := e'
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · apply continuous_pi
    intro i
    let K : D →ₗ[ℝ] ℝ :=
      { toFun q := (e q) i
        map_add' := by intro q r; rw [map_add]; rfl
        map_smul' := by intro c q; rw [map_smul]; rfl }
    exact hLinear K
  · exact ((continuous_admissibleQD_evaluation e).comp (PiLp.continuous_toLp 2 _)).subtype_mk _

end TranscendentalThurston

