module

public import Thurston.Obstruction.MarkedRationalRealisation
public import Thurston.Obstruction.TotalSphereCriterion
public import Thurston.Obstruction.LargeAnnuliNonrealisation
public import Thurston.Obstruction.ThreeMarkedCriterion
public import Thurston.Teichmuller.ThreeMarkedUniqueness
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Automorphism

@[expose] public section

/-! # The rational criterion once unbounded rays produce obstructions -/

open Set Function Filter Topology SurfaceDynamics LiZhongQC TauCeti TauCeti.RiemannSurface
open scoped Manifold ContDiff Matrix
noncomputable section
namespace Thurston.TeichM

local instance markedRationalCriterionSphereChartedSpace : ChartedSpace ℂ (OnePoint ℂ) :=
  OnePoint.instChartedSpace

variable {S : Type} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  {A : Finset S} {f : LocalMap S}

/-- The finite orbit argument supplies the unobstructed rational realisation
as soon as the unbounded ray yields an obstruction. The converse uses
simultaneous pinching and convergence to the fixed point. -/
theorem exists_marked_rational_iff_no_thurstonObstruction_of_escape
    (hg : HasGenus S 0) (hex : ¬ IsExceptionalType 0 A.card 0)
    (h : PullbackHyp (A : Set S) f) (hFull : (f.source : Set S) = univ)
    (hValues : ∃ x y, f.totalize x ≠ f.totalize y) (hni : ¬ Injective f.totalize)
    (e : S → ℕ) (hlocal : ∀ x, IsLocalPowerAt f.totalize x (e x))
    (hbranch : ∀ x, 1 < e x → f.totalize x ∈ A)
    (horb : ¬ HasOrbifoldSignature2222 f.totalize e) (hAnnuli : HasLargeMarkedAnnuli A)
    (hEscape : ¬ Bornology.IsBounded (range fun n : ℕ =>
      (pullbackM hg hex h)^[n] (Teich.base S (A : Set S) : TeichM S A hg hex)) →
        HasThurstonObstruction h.forward) :
    (∃ F : RatFunc ℂ, IsMarkedRationalRealisation f (A : Set S) F) ↔
      ¬ HasThurstonObstruction h.forward := by
  rw [exists_marked_rational_realisation_iff hg hFull hValues]
  by_cases hThree : A.card = 3
  · exact nonempty_holomorphicRealisation_iff_no_thurstonObstruction_of_three_marks hg hThree h
  obtain ⟨k, -, hk⟩ :=
    exists_strictlyDecreasing_pullback_iterate_of_total_sphere hg hex h hFull hValues hni e hlocal hbranch horb
  have hσ : LipschitzWith 1 (pullbackM hg hex h) := LipschitzWith.of_dist_le_mul fun x y => by
    rw [NNReal.coe_one, one_mul]
    change Teich.dist (A : Set S) (Teich.pullback h x) (Teich.pullback h y) ≤ Teich.dist (A : Set S) x y
    exact Teich.dist_pullback_le h x y
  rcases fixedPoint_or_forall_unbounded_of_strict_iterate hσ hk with ⟨p, hp, hUnique, hLimit⟩ | hBound
  · refine ⟨no_thurstonObstruction_of_realisation_of_large_annuli_and_attraction hg hex h hAnnuli ?_,
      fun _ => (Teich.exists_fixed_iff h).1 ⟨p, hp⟩⟩
    intro p' hp' x
    rw [hUnique p' hp']
    exact hLimit x
  · have hObstruction := hEscape (hBound (Teich.base S (A : Set S)))
    constructor
    · intro hR
      obtain ⟨p, hp⟩ := (Teich.exists_fixed_iff h).2 hR
      let p' : TeichM S A hg hex := p
      have hp' : pullbackM hg hex h p' = p' := hp
      have hIter (n : ℕ) : (pullbackM hg hex h)^[n] p' = p' := by
        induction n with
        | zero => rfl
        | succ n ih => rw [Function.iterate_succ_apply', ih, hp']
      exact (hBound p' (Metric.isBounded_range_of_tendsto _ (by
        simpa only [hIter] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => p') atTop (𝓝 p'))))).elim
    · exact fun hNo => (hNo hObstruction).elim

omit [SecondCountableTopology S] in
/-- Rational functions in two marked realisations are conjugate by a
Möbius transformation. In the three-marked case the marked Teichmüller
space is a point, and otherwise the strict iterate gives rigidity. -/
theorem exists_moebius_conjugacy_of_marked_rational_realisations
    (hg : HasGenus S 0) (hex : ¬ IsExceptionalType 0 A.card 0)
    (h : PullbackHyp (A : Set S) f) (hFull : (f.source : Set S) = univ)
    (hValues : ∃ x y, f.totalize x ≠ f.totalize y) (hni : ¬ Injective f.totalize)
    (e : S → ℕ) (hlocal : ∀ x, IsLocalPowerAt f.totalize x (e x))
    (hbranch : ∀ x, 1 < e x → f.totalize x ∈ A)
    (horb : ¬ HasOrbifoldSignature2222 f.totalize e)
    {F₁ F₂ : RatFunc ℂ} (h₁ : IsMarkedRationalRealisation f (A : Set S) F₁)
    (h₂ : IsMarkedRationalRealisation f (A : Set S) F₂) :
    ∃ B : GL (Fin 2) ℂ, ∀ z : OnePoint ℂ,
      MeromorphicFunction.ratFuncEquiv F₂ (B • z) = B • MeromorphicFunction.ratFuncEquiv F₁ z := by
  obtain ⟨R₁, c₁, hc₁⟩ := h₁.exists_intrinsic_model_with_expression hFull
  obtain ⟨R₂, c₂, hc₂⟩ := h₂.exists_intrinsic_model_with_expression hFull
  have hConjugacy : ∃ c : R₁.carrier ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ R₂.carrier,
      ∀ y, R₂.markTarget (f.totalize (R₂.markSource.symm (c y))) =
        c (R₁.markTarget (f.totalize (R₁.markSource.symm y))) := by
    by_cases hThree : A.card = 3
    · obtain ⟨c, ⟨-, -, hc⟩, -⟩ :=
        existsUnique_marked_biholomorphism_of_realisations_three_marks hg hThree h R₁ R₂
      exact ⟨c, fun y => hc y (by rw [hFull]; exact mem_univ _)⟩
    · obtain ⟨c, ⟨-, -, hc⟩, -⟩ :=
        existsUnique_marked_biholomorphism_of_total_sphere_realisations hg hex h hFull hValues hni e
          hlocal hbranch horb R₁ R₂
      exact ⟨c, fun y => hc y (by rw [hFull]; exact mem_univ _)⟩
  obtain ⟨c, hc⟩ := hConjugacy
  let C := (c₁.symm.trans c).trans c₂
  have hC (y : R₁.carrier) : C (c₁ y) = c₂ (c y) := by
    change c₂ (c (c₁.symm (c₁ y))) = _
    rw [c₁.symm_apply_apply]
  obtain ⟨B, hB⟩ := C.exists_coe_eq_smul (by simp)
  refine ⟨B, fun z => ?_⟩
  obtain ⟨y, rfl⟩ := c₁.surjective z
  have hB' (z : OnePoint ℂ) : B • z = C z := (congrFun hB z).symm
  let Q₁ := MeromorphicFunction.ratFuncEquiv F₁
  let Q₂ := MeromorphicFunction.ratFuncEquiv F₂
  let w := R₁.markTarget (f.totalize (R₁.markSource.symm y))
  change Q₂ (B • c₁ y) = B • Q₁ (c₁ y)
  calc
    Q₂ (B • c₁ y) = Q₂ (c₂ (c y)) := congrArg Q₂ ((hB' _).trans (hC y))
    _ = c₂ (R₂.markTarget (f.totalize (R₂.markSource.symm (c y)))) := (hc₂ (c y)).symm
    _ = c₂ (c w) := congrArg c₂ (hc y)
    _ = B • c₁ w := ((hB' _).trans (hC w)).symm
    _ = B • Q₁ (c₁ y) := congrArg (B • ·) (hc₁ y)

end Thurston.TeichM