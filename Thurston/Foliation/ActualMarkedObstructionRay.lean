module

public import Thurston.Foliation.MarkedGeneralisedObstruction
public import Thurston.Foliation.ActualRayElapsedDistance
public import Thurston.Teichmuller.ExactMarkedTeichmullerRay
public import Thurston.Cylinder.AdmissibleRayInputs

@[expose] public section

/-! # An unbounded pullback orbit gives a ray of exact marked surfaces -/

open Set Function Topology SurfaceDynamics LiZhongQC
open scoped Manifold ContDiff ENNReal

noncomputable section
namespace Thurston.TeichM

open LZBridge

universe u
variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S} {g : ℕ}

/-- In the identity marking, the marked point set is the original set. -/
theorem base_markImage_eq (A : Finset S) : ((MarkedStructure.base S).markImage A : Finset S) = A :=
  Finset.ext fun x => (MarkedStructure.base S).mem_markImage A x

/-- Read a quadratic differential on the punctured reference surface
in the punctured carrier of its identity marking. -/
def baseMarkedQuadraticDifferential (q : puncturedOpens A → ℂ → ℂ) :
    puncturedOpens ((MarkedStructure.base S).markImage A) → ℂ → ℂ :=
  cast (congrArg (fun P : Finset S => puncturedOpens P → ℂ → ℂ) (base_markImage_eq A).symm) q

/-- The representative and norm data of the chosen generalised
obstruction, with finite area and a null vertical exceptional set,
on the actual marked pullbacks. -/
theorem exists_actual_marked_obstruction_ray_of_unbounded_orbit
    (hg : HasGenus S g) (hex : ¬ IsExceptionalType g A.card 0)
    (hthree : ¬ (g = 0 ∧ A.card = 3))
    (R : (puncturedOpens ((MarkedStructure.base S).markImage A) → ℂ → ℂ) →
      (SimpleClass A → ℝ≥0∞) → Prop)
    (hMF : ∀ (e : admissibleQDInterior (baseStructure S A hg) ≃ₗ[ℝ]
        EuclideanSpace ℝ (Fin (Module.finrank ℝ (admissibleQDInterior (baseStructure S A hg)))))
      (o : TeichM S A hg hex),
      toLZTeich hg o = finiteTypeBaseClass hg A →
      ∃ M : MeasuredFoliationGeometry hg hex e o,
        ∀ v, quadDiffNorm (e.symm v).1 = 1 →
          R (baseMarkedQuadraticDifferential (e.symm v).1) (M.vertical v).1)
    {f : LocalMap S} (h : PullbackHyp (A : Set S) f)
    (hσ : LipschitzWith 1 (pullbackM hg hex h)) {x : TeichM S A hg hex}
    (horb : ¬ Bornology.IsBounded (range fun n => (pullbackM hg hex h)^[n] x)) :
    let m₀ := MarkedStructure.base S
    ∃ (m : ℝ → MarkedStructure S) (q : puncturedOpens (m₀.markImage A) → ℂ → ℂ)
      (G : SimpleClass A → ℝ≥0∞) (C : ℝ≥0∞),
      R q G ∧ quadDiffNorm q = 1 ∧ IsHolQuadDiff q ∧ q ≠ 0 ∧ IsAreaNull (s26v_E (-q)) ∧
      C ≠ 0 ∧ C ≠ ⊤ ∧
      (∀ k t, 0 ≤ t → normSq (h.pb^[k] (m t)) G ≤
        C * ENNReal.ofReal (Real.exp (-(2 * t)))) ∧
      (∀ k s t, 0 ≤ s → s ≤ t →
        MarkedStructure.teichDist (A : Set S) (h.pb^[k] (m s)) (h.pb^[k] (m t)) ≤ t - s) ∧
      (∀ k, 0 < normSq (h.pb^[k] (m 0)) G) ∧
      ∀ t ≥ 0, ∃ r : puncturedOpens ((m t).markImage A) → ℂ → ℂ,
        IsTeichmullerMap ((m₀.puncturedMarking A).symm.trans ((m t).puncturedMarking A))
          q r (teichRayParameter t) := by
  dsimp only
  obtain ⟨e, o, F, v, d, B, M, hR, hVert, hunit, -, hOb, hbase, hN, hrep⟩ :=
    exists_marked_generalised_obstruction_of_unbounded_orbit hg hex hthree
      (fun e _ M => ∀ v, quadDiffNorm (e.symm v).1 = 1 →
        R (baseMarkedQuadraticDifferential (e.symm v).1) (M.vertical v).1) hMF hσ horb
  obtain ⟨m, hm⟩ := exists_exact_marked_teichmuller_ray hg hex (F.ray d) hbase hrep
  have hgA : g ≠ 0 ∨ A.card ≠ 0 := by
    by_contra! hn
    exact hex (Or.inl (by rw [hn.1, hn.2]))
  obtain ⟨Y, T, r, -, -, hT⟩ := hrep 1 zero_lt_one
  obtain ⟨hq, hqne, -, hnull⟩ := cylinder_asymptotic_analytic_inputs hgA hex
    (baseStructure S A hg) Y.X (teichRayParameter_pos zero_lt_one) ⟨(e.symm v).2, hT⟩
  obtain ⟨hC, hCfin, hnorm⟩ := normSq_pullback_iterate_le_of_marked_ray_obstruction hg hex
    h F d hOb hN m (fun t ht => (hm t ht).1)
  obtain ⟨hDist, hPositive⟩ := dist_and_pos_norm_of_actual_ray_representatives hg hex
    h hσ F d hN m (fun t ht => (hm t ht).1)
  have hdata {P : Finset S} (hP : P = A) :
      let q : puncturedOpens P → ℂ → ℂ :=
        cast (congrArg (fun P : Finset S => puncturedOpens P → ℂ → ℂ) hP.symm) (e.symm v).1
      quadDiffNorm q = 1 ∧ IsHolQuadDiff q ∧ q ≠ 0 ∧ IsAreaNull (s26v_E (-q)) ∧
      ∀ t ≥ 0, ∃ (T : puncturedOpens P ≃ₜ puncturedOpens ((m t).markImage A))
        (r : puncturedOpens ((m t).markImage A) → ℂ → ℂ),
        (∀ s : puncturedOpens P, (T s : (m t).carrier) = (m t).marking s) ∧
        IsTeichmullerMap T q r (teichRayParameter t) := by
    subst P
    refine ⟨hunit, hq, hqne, hnull, fun t ht => ?_⟩
    obtain ⟨r, hr⟩ := (hm t ht).2
    exact ⟨(m t).puncturedMarking A, r, fun _ => rfl, hr⟩
  let q := baseMarkedQuadraticDifferential (e.symm v).1
  obtain ⟨hqunit, hqhol, hqne', hqnull, hqray⟩ := hdata (base_markImage_eq A)
  have hRG : R q (F.vert d).1 := hVert.symm ▸ hR v hunit
  refine ⟨m, q, (F.vert d).1, ENNReal.ofReal B ^ 2,
    hRG, hqunit, hqhol, hqne', hqnull, hC, hCfin, hnorm, hDist, hPositive, fun t ht => ?_⟩
  obtain ⟨T, r, hT, hqT⟩ := hqray t ht
  have heq : T = ((MarkedStructure.base S).puncturedMarking A).symm.trans
      ((m t).puncturedMarking A) := Homeomorph.ext fun s => Subtype.ext (hT s)
  exact ⟨r, heq ▸ hqT⟩

end Thurston.TeichM
