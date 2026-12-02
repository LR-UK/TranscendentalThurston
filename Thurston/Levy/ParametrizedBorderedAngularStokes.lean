module

public import Thurston.Levy.AngularIntegralWinding
public import Thurston.Levy.BoundaryCircleIntegral
public import Thurston.Levy.BorderedAngularStokes

@[expose] public section

/-! # Stokes with the original and excised boundary circles -/

open Set Function Topology TauCeti
open scoped Manifold ContDiff BigOperators

noncomputable section

namespace Thurston

local instance : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local notation "Ibd" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))

/-- Stokes on the phase of a nonzero coefficient gives its boundary
winding in terms of the local winding on the excised disks. The
boundary parametrisations keep the disk-positive convention on each
excised circle, so their orientation as boundary of the remaining
surface is reversed. -/
theorem sum_boundary_windings_eq_divisor_orders_of_parametrised_smooth_phase
    {M I P : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Fintype I] [Fintype P]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    (o : Manifold.Orientation (𝓡∂ 2) M (Fin 2))
    (phase : M → AddCircle (2 * Real.pi)) (hPhase : ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ phase)
    (γ : I ⊕ P → AddCircle (1 : ℝ) → (𝓡∂ 2).boundary M)
    (hγ : ∀ j, IsOpenEmbedding (γ j))
    (hγd : ∀ j, MDifferentiable 𝓘(ℝ) Ibd (γ j))
    (hDis : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j)))
    (hCover : ∀ x, ∃ i, x ∈ range (γ i))
    (hPositive : ∀ i x,
      letI : IsManifold Ibd 1 ((𝓡∂ 2).boundary M) := isManifold_boundary M
      Manifold.Orientation.IsOrientationPreservingAt (AddCircle.orientation 1)
        (boundaryOrientation o) (γ (.inl i)) x)
    (hNegative : ∀ p x,
      letI : IsManifold Ibd 1 ((𝓡∂ 2).boundary M) := isManifold_boundary M
      Manifold.Orientation.IsOrientationReversingAt (AddCircle.orientation 1)
        (boundaryOrientation o) (γ (.inr p)) x)
    (f : I ⊕ P → C(Circle, {z : ℂ // z ≠ 0}))
    (hSmooth : ∀ j, ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (nonzeroLoopAngularPhase (f j)))
    (hEq : ∀ j, phase ∘ ((Subtype.val : (𝓡∂ 2).boundary M → M) ∘ γ j) =
      nonzeroLoopAngularPhase (f j))
    (order : P → ℤ) (hOrder : ∀ p, nonzeroLoopDegree (f (.inr p)) = order p) :
    (∑ i, nonzeroLoopDegree (f (.inl i))) = ∑ p, order p := by
  classical
  let : IsManifold Ibd 1 ((𝓡∂ 2).boundary M) := isManifold_boundary M
  let : CompactSpace ((𝓡∂ 2).boundary M) :=
    isCompact_iff_compactSpace.1 (𝓡∂ 2).isClosed_boundary_of_finiteDimensional.isCompact
  have hBoundary : MDifferentiable Ibd (𝓡∂ 2) (Subtype.val : (𝓡∂ 2).boundary M → M) :=
    (isSmoothEmbedding_subtypeVal_boundary (n := 1) (k := 1) M).contMDiff.mdifferentiable one_ne_zero
  let θ := AddCircle.timeForm (2 * Real.pi)
  let φ := SmoothForm.mpullback phase hPhase θ
  let positive : I ⊕ P → Bool := Sum.elim (fun _ => true) (fun _ => false)
  have hSign (j : I ⊕ P) : if positive j
      then ∀ x, Manifold.Orientation.IsOrientationPreservingAt (AddCircle.orientation 1)
        (boundaryOrientation o) (γ j) x
      else ∀ x, Manifold.Orientation.IsOrientationReversingAt (AddCircle.orientation 1)
        (boundaryOrientation o) (γ j) x := by
    cases j
    · exact hPositive _
    · exact hNegative _
  have hBd₁ : IsSmoothForm Ibd 1 (boundaryRestriction φ.1) :=
    (φ.isSmoothForm.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).boundaryRestriction
  have hBd : IsSmoothForm Ibd 0 (boundaryRestriction φ.1) := hBd₁.of_le (by decide)
  have hMaps (j : I ⊕ P) :
      mpullback 𝓘(ℝ) Ibd (γ j) (boundaryRestriction φ.1) =
        (SmoothForm.mpullback (nonzeroLoopAngularPhase (f j)) (hSmooth j) θ).1 := by
    have hPd := hPhase.mdifferentiable (by simp)
    change mpullback 𝓘(ℝ) Ibd (γ j)
        (boundaryRestriction (SmoothForm.mpullback phase hPhase θ).1) = _
    rw [boundaryRestriction_eq_mpullback, SmoothForm.coe_mpullback,
      ← mpullback_comp hBoundary hPd, ← mpullback_comp (hγd j) (hPd.comp hBoundary),
      SmoothForm.coe_mpullback]
    congr 1
    exact hEq j
  have hIntCircle (j : I ⊕ P) :
      integralTopForm (AddCircle.orientation 1)
        (mpullback 𝓘(ℝ) Ibd (γ j) (boundaryRestriction φ.1)) =
      (nonzeroLoopDegree (f j) : ℝ) * (2 * Real.pi) :=
    (congrArg (integralTopForm (AddCircle.orientation 1)) (hMaps j)).trans
      (integralTopForm_nonzeroLoopAngularPhase (f j) (hSmooth j))
  have hInt :
      integralTopForm (boundaryOrientation o) (boundaryRestriction φ.1) =
        ((∑ i, (nonzeroLoopDegree (f (.inl i)) : ℝ)) -
          ∑ p ∈ (Finset.univ : Finset P), (order p : ℝ)) * (2 * Real.pi) := by
    rw [integralTopForm_eq_sum_circle_component_integrals (boundaryOrientation o)
      (boundaryRestriction φ.1) hBd γ hγ hDis hCover positive hSign]
    simp_rw [hIntCircle]
    rw [Fintype.sum_sum_type]
    simp [positive, hOrder, Finset.sum_neg_distrib, ← Finset.sum_mul, sub_eq_add_neg, add_mul]
  exact sum_boundary_windings_eq_divisor_orders_of_smooth_phase o phase hPhase
    (fun i => nonzeroLoopDegree (f (.inl i))) (Finset.univ : Finset P) order hInt

end Thurston
