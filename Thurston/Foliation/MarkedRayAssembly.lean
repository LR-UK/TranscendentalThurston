module

public import Thurston.Foliation.MeasuredRayData
public import Thurston.Modulus.WeightedCurveFiniteness
public import Thurston.Teichmuller.UnitAreaRayCoordinates

@[expose] public section

/-! # The foliation data on the actual normalised marked rays -/

open Set Filter Function Topology Metric LiZhongQC
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section
namespace Thurston.TeichM

universe u
variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S} {g : ℕ}
  (hg : HasGenus S g) (hex : ¬ IsExceptionalType g A.card 0)

open LZBridge

local notation "D" => admissibleQDInterior (baseStructure S A hg)
local notation "V" => EuclideanSpace ℝ (Fin (Module.finrank ℝ D))
local notation "Q" => {v : V // v ∈ sphere (0 : V) 1}
local notation "T" => TeichM S A hg hex

/-- The classical geometric inputs for the intersection-function
measured foliation model, including the identification of the
quadratic-differential vertical foliations. -/
structure MeasuredFoliationGeometry (e : D ≃ₗ[ℝ] V) (o : T) where
  i : FiniteMF o → FiniteMF o → ℝ
  continuous_i : Continuous fun p : FiniteMF o × FiniteMF o => i p.1 p.2
  zero_right : ∀ F, i F (FiniteMF.zero o) = 0
  simple_right : ∀ F t α,
    i F (FiniteMF.weighted (teichNormSq_weightedCurve_ne_top hg hex o) t α) =
      (t : ℝ) * (F.1 α).toReal
  intersection_le_norm_mul : ∀ x H L, i H L ≤ foliationNorm hg hex x H * foliationNorm hg hex x L
  exists_dual : ∀ x H, ∃ L, foliationNorm hg hex x L ≤ 1 ∧ foliationNorm hg hex x H ≤ i H L
  vertical_pair : ∀ x y : T, ∃ F : FiniteMF o,
    foliationNorm hg hex y F = 1 ∧ foliationNorm hg hex x F = Real.exp (-dist x y)
  disjoint_add : ∀ H H', i H H' = 0 → ∃ K, ∀ L, i K L = i H L + i H' L
  /-- The Hubbard–Masur Euclidean model of the measured-foliation space. -/
  euclideanModel : FiniteMF o ≃ₜ (Fin (Module.finrank ℝ D) → ℝ)
  vertical : V → FiniteMF o
  continuous_vertical : ContinuousOn vertical {v | quadDiffNorm (e.symm v).1 = 1}
  vertical_base : ∀ v, quadDiffNorm (e.symm v).1 = 1 → foliationNorm hg hex o (vertical v) = 1
  vertical_on_teichMap : ∀ v, quadDiffNorm (e.symm v).1 = 1 → ∀ (x : T) (t : ℝ), 0 < t →
    ∀ (B : MarkedFiniteTypeRS (puncturedOpens A) g A.card 0)
      (f : puncturedOpens A ≃ₜ B.X.carrier) (r : B.X.carrier → ℂ → ℂ),
      Quot.mk _ B = toLZTeich hg x →
      (B.marking : C(puncturedOpens A, B.X.carrier)).Homotopic f →
      IsTeichmullerMap f (e.symm v).1 r (teichRayParameter t) →
      foliationNorm hg hex x (vertical v) = Real.exp (-t)

/-- The geometric foliation input gives the marked ray record. The
directions retain their unit-area differential and actual Teichmüller
representatives for use in the obstruction extraction. -/
theorem exists_markedFoliationData_with_unitArea_rays
    (hthree : ¬ (g = 0 ∧ A.card = 3))
    (P : ∀ (e : D ≃ₗ[ℝ] V) (o : T), MeasuredFoliationGeometry hg hex e o → Prop)
    (hMF : ∀ (e : D ≃ₗ[ℝ] V) (o : T), toLZTeich hg o = finiteTypeBaseClass hg A →
      ∃ M : MeasuredFoliationGeometry hg hex e o, P e o M) :
    ∃ (e : D ≃ₗ[ℝ] V) (o : T) (F : FoliationData T (FiniteMF o) Q o) (init : Q → V)
      (M : MeasuredFoliationGeometry hg hex e o),
      P e o M ∧ (∀ q, F.vert q = M.vertical (init q)) ∧
      Continuous init ∧ (∀ q, quadDiffNorm (e.symm (init q)).1 = 1) ∧
      toLZTeich hg o = finiteTypeBaseClass hg A ∧
      (∀ x L, F.N x L = foliationNorm hg hex x L) ∧
      ∀ (q : Q) t, 0 < t →
        ∃ (B : MarkedFiniteTypeRS (puncturedOpens A) g A.card 0)
          (f : puncturedOpens A ≃ₜ B.X.carrier) (r : B.X.carrier → ℂ → ℂ),
          Quot.mk _ B = toLZTeich hg (F.ray q t) ∧
          (B.marking : C(puncturedOpens A, B.X.carrier)).Homotopic f ∧
          IsTeichmullerMap f (e.symm (init q)).1 r (teichRayParameter t) := by
  obtain ⟨e, o, ray, init, hc, hci, ho, hU, hz, hgeod, honto, hrep⟩ :=
    exists_continuous_unitArea_geodesic_rays hg hex hthree
  obtain ⟨M, hP⟩ := hMF e o ho
  have hv : Continuous (M.vertical ∘ init) := continuousOn_univ.1
    (M.continuous_vertical.comp hci.continuousOn fun q _ => hU q)
  have hvray (q : Q) (t : ℝ) (ht : 0 ≤ t) :
      foliationNorm hg hex (ray q t) ((M.vertical ∘ init) q) = Real.exp (-t) := by
    rcases ht.eq_or_lt with h | h
    · subst t
      rw [hz, neg_zero, Real.exp_zero]
      exact M.vertical_base _ (hU q)
    · obtain ⟨B, f, r, hB, hBmark, hMap⟩ := hrep q t h
      exact M.vertical_on_teichMap _ (hU q) _ _ h B f r hB hBmark hMap
  let F := foliationDataOfFiniteMF hg hex ray (M.vertical ∘ init) M.i M.continuous_i
    (teichNormSq_weightedCurve_ne_top hg hex o) M.zero_right M.simple_right
    M.vertical_pair hc hgeod hz honto hv hvray
    M.intersection_le_norm_mul M.exists_dual M.disjoint_add M.euclideanModel
  exact ⟨e, o, F, init, M, hP, fun _ => rfl, hci, hU, ho, fun _ _ => rfl, hrep⟩

end Thurston.TeichM
