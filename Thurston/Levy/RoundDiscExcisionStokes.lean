module

public import Thurston.Levy.RoundDiscRegularSublevel
public import Thurston.Levy.RoundSublevelBoundaryOrientation
public import Thurston.Levy.RoundSublevelBoundaryParametrization
public import Thurston.Levy.ParametrizedBorderedAngularStokes
public import Thurston.Levy.SmoothArgumentCircle

@[expose] public section

/-! # Angular Stokes on the complement of finitely many round discs -/

open Set Function Filter Metric Topology TauCeti
open scoped Manifold ContDiff BigOperators TauCeti.ComplexManifold

noncomputable section

namespace Thurston

local instance : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local notation "Ibd" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
local notation "IC" => 𝓘(ℝ, ℂ)

/-- For a smooth nonvanishing scalar on the complement of disjoint round
discs, the sum of its counterclockwise winding numbers on the circles
vanishes. All circles are oriented negatively as boundary of the
complement. -/
theorem sum_windings_eq_zero_on_complement_of_round_discs
    {X I : Type*} [Fintype I] [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    (D : I → PartialDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ℂ X ω) (r : I → ℝ) (hr : ∀ i, 0 < r i)
    (hSource : ∀ i, closedBall 0 (r i) ⊆ (D i).source)
    (hDis : Pairwise fun i j => Disjoint (D i '' closedBall 0 (r i)) (D j '' closedBall 0 (r j)))
    (u : X → ℂ)
    (hU : ∀ x ∉ ⋃ i, D i '' ball 0 (r i), ContMDiffAt IC IC ∞ u x)
    (hU₀ : ∀ x ∉ ⋃ i, D i '' ball 0 (r i), u x ≠ 0)
    (loops : I → C(Circle, {z : ℂ // z ≠ 0}))
    (hLoop : ∀ i t, (loops i t : ℂ) = u (D i ((r i : ℂ) * (t : ℂ)))) :
    ∑ i, nonzeroLoopDegree (loops i) = 0 := by
  classical
  let : IsManifold IC ∞ X := IsManifold.restrictScalars ℝ
    ((inferInstance : IsManifold 𝓘(ℂ) ω X).of_le le_top)
  let Dr (i : I) := realRoundCoordinate (D i)
  obtain ⟨F, hF, hReg, hK, hZero, hOut⟩ :=
    exists_regular_sublevel_compl_round_discs Dr r hr hSource hDis
  have hn : Module.finrank ℝ ℂ = 1 + 1 := Complex.finrank_real_complex
  let M := {x : X // F x ≤ 0}
  let hF₁ : ContMDiff IC 𝓘(ℝ) 1 F := hF.of_le (by simp)
  letI := scalarRegularSublevelChartedSpace hF₁ hReg hn
  let : IsManifold (𝓡∂ 2) ∞ M :=
    isManifold_scalarRegularSublevel hReg hn (by simp : (1 : ℕ∞ω) ≤ ∞) hF
  let : IsManifold Ibd 1 ((𝓡∂ 2).boundary M) := isManifold_boundary (n := 1) (k := 1) M
  let : CompactSpace M :=
    isCompact_iff_compactSpace.1 ((isClosed_le hF.continuous continuous_const).isCompact)
  let o := (complexSurfaceOrientation X).scalarRegularSublevel hF₁ hReg hn
  obtain ⟨Γ, hΓe, hΓd, hΓSep, hΓCover, hΓEq⟩ :=
    exists_round_sublevel_boundary_parametrization hF hReg Dr r hr hSource hDis hZero hn
  have hΓSign (i : I) (t : AddCircle (1 : ℝ)) :
      Manifold.Orientation.IsOrientationReversingAt (AddCircle.orientation 1)
        (boundaryOrientation o) (Γ i) t :=
    roundCircleParam_orientation_reversing_on_exterior hF hReg hn (D i) (r i) (hr i)
      (hSource i) (hOut i) (Γ i) (hΓd i) (hΓEq i) t
  let phase (x : M) := (Complex.arg (u x.1) : AddCircle (2 * Real.pi))
  have hMi : ContMDiff (𝓡∂ 2) IC ∞ (Subtype.val : M → X) :=
    contMDiff_subtypeVal_scalarRegularSublevel hReg hn (by simp : (1 : ℕ∞ω) ≤ ∞) hF
  have hPhase : ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ phase := by
    intro x
    have hx : (x : X) ∉ ⋃ i, D i '' ball 0 (r i) := (Set.ext_iff.1 hK _).1 x.2
    let angle (z : ℂ) : AddCircle (2 * Real.pi) := (Complex.arg z : AddCircle (2 * Real.pi))
    have hAngle : ContMDiffAt IC 𝓘(ℝ) ∞ angle (u x.1) :=
      contMDiffAt_arg_toAddCircle (hU₀ _ hx)
    exact ContMDiffAt.comp (g := angle) x hAngle ((hU _ hx).comp x (hMi x))
  have hLoopPhase (i : I) (t : AddCircle (1 : ℝ)) :
      nonzeroLoopAngularPhase (loops i) t =
        (Complex.arg (u (D i (roundCircleParam (r i) t))) : AddCircle (2 * Real.pi)) := by
    simp only [nonzeroLoopAngularPhase_eq_arg, hLoop, roundCircleParam]
  have hSmooth (i : I) : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (nonzeroLoopAngularPhase (loops i)) := by
    intro t
    have hS : roundCircleParam (r i) t ∈ sphere 0 (r i) := by
      rw [mem_sphere_zero_iff_norm]
      simp [roundCircleParam, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr i)]
    have hDO : roundCircleParam (r i) t ∈ (D i).source :=
      hSource i (sphere_subset_closedBall hS)
    have hAS : ContMDiffAt IC IC (∞ : ℕ∞ω) (D i) (roundCircleParam (r i) t) :=
      (Dr i).contMDiffOn_toFun.contMDiffAt ((Dr i).open_source.mem_nhds hDO)
    have hx : F (D i (roundCircleParam (r i) t)) = 0 :=
      (Set.ext_iff.1 hZero _).2 (mem_iUnion.2 ⟨i, _, hS, rfl⟩)
    have hx' : D i (roundCircleParam (r i) t) ∉ ⋃ i, D i '' ball 0 (r i) :=
      (Set.ext_iff.1 hK _).1 hx.le
    have hA := (contMDiffAt_arg_toAddCircle (hU₀ _ hx')).comp t
      ((hU _ hx').comp t (hAS.comp t (contMDiff_roundCircleParam _ t)))
    exact hA.congr_of_eventuallyEq (Filter.Eventually.of_forall (hLoopPhase i))
  have hEq (i : I) :
      phase ∘ ((Subtype.val : (𝓡∂ 2).boundary M → M) ∘ Γ i) =
        nonzeroLoopAngularPhase (loops i) := by
    funext t
    have h := (hLoopPhase i t).symm
    change (Complex.arg (u ((Γ i t).1 : X)) : AddCircle (2 * Real.pi)) = _
    rwa [hΓEq i t]
  let J := Empty ⊕ I
  let Γ' : J → AddCircle (1 : ℝ) → (𝓡∂ 2).boundary M := Sum.elim Empty.elim Γ
  let loops' : J → C(Circle, {z : ℂ // z ≠ 0}) := Sum.elim Empty.elim loops
  have hΓSep' : Pairwise fun i j => Disjoint (range (Γ' i)) (range (Γ' j)) := by
    intro i j hij
    cases i with
    | inl i => exact i.elim
    | inr i =>
      cases j with
      | inl j => exact j.elim
      | inr j => exact hΓSep (fun h => hij (congrArg Sum.inr h))
  have hZ := sum_boundary_windings_eq_divisor_orders_of_parametrised_smooth_phase
    (I := Empty) (P := I) o phase hPhase Γ'
    (fun j => by cases j with | inl e => exact e.elim | inr i => exact hΓe i)
    (fun j => by cases j with | inl e => exact e.elim | inr i => exact hΓd i)
    hΓSep' (fun x => by
      obtain ⟨i, hi⟩ := hΓCover x
      exact ⟨Sum.inr i, hi⟩)
    (fun e => e.elim) hΓSign
    loops'
    (fun j => by cases j with | inl e => exact e.elim | inr i => exact hSmooth i)
    (fun j => by cases j with | inl e => exact e.elim | inr i => exact hEq i)
    (fun i => nonzeroLoopDegree (loops i)) (fun _ => rfl)
  simpa using hZ.symm

end Thurston
