module

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Stokes
public import TauCeti.Geometry.Manifold.Orientation.AddCircle
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.ChangeOfVariables

@[expose] public section

/-! # Integrating over finitely many parametrised boundary circles -/

open Set Function Filter Topology TauCeti
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

local instance : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩

/-- Decompose a compact one-manifold integral into its oriented circle
parametrisations. Each parametrisation has its own orientation sign. -/
theorem integralTopForm_eq_sum_circle_component_integrals
    {E H M J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [Fintype J] (o : Manifold.Orientation I M (Fin 1))
    (φ : RoughForm I M ℝ 1) (hφ : IsSmoothForm I 0 φ)
    (γ : J → AddCircle (1 : ℝ) → M) (hγ : ∀ j, IsOpenEmbedding (γ j))
    (hDis : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j)))
    (hCover : ∀ x : M, ∃ i, x ∈ range (γ i))
    (positive : J → Bool)
    (hOrientation : ∀ i, if positive i then ∀ x,
        Manifold.Orientation.IsOrientationPreservingAt (AddCircle.orientation 1) o (γ i) x
      else ∀ x, Manifold.Orientation.IsOrientationReversingAt (AddCircle.orientation 1) o (γ i) x) :
    integralTopForm o φ = ∑ i, (if positive i then (1 : ℝ) else -1) *
      integralTopForm (AddCircle.orientation 1) (mpullback 𝓘(ℝ) I (γ i) φ) := by
  classical
  let U (i : J) := range (γ i)
  let ψ (i : J) : RoughForm I M ℝ 1 := fun x => if x ∈ U i then φ x else 0
  have hOpen (i : J) : IsOpen (U i) := (hγ i).isOpen_range
  have hClosed (i : J) : IsClosed (U i) := (isCompact_range (hγ i).continuous).isClosed
  have hSup (i : J) : _root_.tsupport (α := E [⋀^Fin 1]→L[ℝ] ℝ) (ψ i) ⊆ U i := by
    apply closure_minimal ?_ (hClosed i)
    intro x hx
    by_contra h
    exact hx (ite_eq_right h)
  have hS (i : J) : IsSmoothForm I 0 (ψ i) := by
    rw [isSmoothForm_def]
    intro x
    by_cases hx : x ∈ U i
    · apply (hφ.contMDiff x).congr_of_eventuallyEq
      filter_upwards [(hOpen i).mem_nhds hx] with y hy
      simp [ψ, hy]
    · apply ((IsSmoothForm.zero (I := I) (M := M) (F := ℝ) (k := 1) 0).contMDiff x).congr_of_eventuallyEq
      filter_upwards [(hClosed i).isOpen_compl.mem_nhds hx] with y hy
      have hy' : y ∉ U i := hy
      simp [ψ, hy']
  let b := Module.finBasisOfFinrankEq ℝ E (by simpa using o.card_eq.symm)
  have hInt (i : J) : IntegrableTopForm (ψ i) :=
    (hS i).integrableTopForm ((_root_.isClosed_tsupport _).isCompact) b
  have hSplit : φ = ∑ i, ψ i := by
    funext x
    obtain ⟨i, hi⟩ := hCover x
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · exact (ite_eq_left (show x ∈ U i from hi)).symm
    · intro j _ hj
      have h : x ∉ U j := fun h => disjoint_left.1 (hDis hj) h hi
      exact ite_eq_right h
    · exact fun h => (h (Finset.mem_univ i)).elim
  have hPull (i : J) : mpullback 𝓘(ℝ) I (γ i) (ψ i) = mpullback 𝓘(ℝ) I (γ i) φ := by
    funext x
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [mpullback_apply, mpullback_apply]
    rw [show ψ i (γ i x) = φ (γ i x) by simp [ψ, U]]
  calc
    _ = ∑ i, integralTopForm o (ψ i) := by
      calc
        _ = integralTopForm o (∑ i, ψ i) := congrArg (integralTopForm o) hSplit
        _ = _ := integralTopForm_sum o ψ Finset.univ (fun i _ => hInt i)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      cases h : positive i
      · have hi : ∀ x, Manifold.Orientation.IsOrientationReversingAt (AddCircle.orientation 1) o (γ i) x := by
          simpa [h] using hOrientation i
        have he := (hγ i).integralTopForm_mpullback_of_isOrientationReversingAt hi (hSup i)
        rw [hPull i] at he
        simp [he]
      · have hi : ∀ x, Manifold.Orientation.IsOrientationPreservingAt (AddCircle.orientation 1) o (γ i) x := by
          simpa [h] using hOrientation i
        have he := (hγ i).integralTopForm_mpullback_of_isOrientationPreservingAt hi (hSup i)
        rw [hPull i] at he
        simpa [h] using he.symm

end Thurston
