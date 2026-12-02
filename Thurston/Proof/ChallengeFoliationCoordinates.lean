module

public import Thurston.Proof.ChallengeModulusAdapter
public import Thurston.Foliation.TeichNorm
public import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public section

open Set Function Topology
open scoped ENNReal NNReal Manifold ContDiff

noncomputable section
namespace TranscendentalThurston

universe u
variable {S : Type u} [TopologicalSpace S] [T2Space S]
  [ConnectedSpace S] [CompactSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]

/-- Relabel intersection coordinates by the equivalence of curve classes. -/
def foliationCoordinates (A : Finset S) :
    (CurveClass surfacePredicates (A : Set S) → ℝ≥0∞) ≃ₜ (Thurston.SimpleClass A → ℝ≥0∞) :=
  Homeomorph.piCongrLeft (Y := fun _ => ℝ≥0∞) (curveClassEquiv A)

@[simp]
theorem foliationCoordinates_apply (A : Finset S)
    (F : CurveClass surfacePredicates (A : Set S) → ℝ≥0∞)
    (α : CurveClass surfacePredicates (A : Set S)) :
    foliationCoordinates A F (curveClassEquiv A α) = F α := by
  exact Equiv.piCongrLeft_apply_apply _ _ _ _

theorem foliationCoordinates_weighted (A : Finset S) (w : ℝ≥0)
    (α : CurveClass surfacePredicates (A : Set S)) :
    foliationCoordinates A (weightedCurve surfacePredicates w α) =
      Thurston.weightedCurve A w (curveClassEquiv A α) := by
  funext β
  obtain ⟨a, rfl⟩ := (curveClassEquiv A).surjective β
  rw [foliationCoordinates_apply]
  change (w : ℝ≥0∞) * ↑(geometricIntersection surfacePredicates α a) =
      (w : ℝ≥0∞) * ↑((curveClassEquiv A α).int (curveClassEquiv A a))
  rw [geometricIntersection_eq_native]

theorem foliationNormSq_eq_native (A : Finset S) (m : Thurston.MarkedStructure S)
    (F : CurveClass surfacePredicates (A : Set S) → ℝ≥0∞) :
    foliationNormSq surfacePredicates (publicMarkedStructure m) F =
      Thurston.normSq m (foliationCoordinates A F) := by
  unfold foliationNormSq Thurston.normSq
  let e := curveClassEquiv A
  let G (β : Thurston.SimpleClass A) := (foliationCoordinates A F β) ^ 2 * β.mod m
  calc
    _ = ⨆ α, G (e α) := by
      congr 1
      funext α
      change F α ^ 2 * curveModulus surfacePredicates (publicMarkedStructure m) α =
        (foliationCoordinates A F (curveClassEquiv A α)) ^ 2 * (curveClassEquiv A α).mod m
      rw [foliationCoordinates_apply, curveModulus_eq_native A m]
    _ = ⨆ β, G β := e.iSup_comp

/-- The closure of the weighted-curve coordinates is independent of
the choice of labels. -/
theorem foliationCoordinates_mem_MF (A : Finset S)
    (F : CurveClass surfacePredicates (A : Set S) → ℝ≥0∞) :
    (F ∈ closure {G | ∃ (w : ℝ≥0) (α : CurveClass surfacePredicates (A : Set S)),
      G = weightedCurve surfacePredicates w α} ∨ F = 0) ↔ foliationCoordinates A F ∈ Thurston.MF A := by
  let U : Set (CurveClass surfacePredicates (A : Set S) → ℝ≥0∞) :=
    {G | ∃ (w : ℝ≥0) (α : CurveClass surfacePredicates (A : Set S)),
      G = weightedCurve surfacePredicates w α}
  let e := foliationCoordinates A
  have hImage : e '' U = range (fun p : ℝ≥0 × Thurston.SimpleClass A =>
      Thurston.weightedCurve A p.1 p.2) := by
    ext G
    constructor
    · rintro ⟨_, ⟨w, α, rfl⟩, rfl⟩
      exact ⟨(w, curveClassEquiv A α), (foliationCoordinates_weighted A w α).symm⟩
    · rintro ⟨⟨w, β⟩, rfl⟩
      refine ⟨weightedCurve surfacePredicates w ((curveClassEquiv A).symm β),
        ⟨w, _, rfl⟩, ?_⟩
      simpa only [e, Equiv.apply_symm_apply] using
        foliationCoordinates_weighted A w ((curveClassEquiv A).symm β)
  have hZero : e 0 = 0 := by
    funext β
    obtain ⟨α, rfl⟩ := (curveClassEquiv A).surjective β
    exact foliationCoordinates_apply A 0 α
  change (F ∈ closure U ∨ F = 0) ↔ e F ∈ Thurston.MF A
  rw [Thurston.MF, mem_union, ← hImage, ← e.image_closure, mem_singleton_iff, ← hZero]
  exact or_congr e.injective.mem_set_image.symm e.injective.eq_iff.symm

/-- The measured-foliation space and its finite-norm condition are
preserved by relabelling the intersection coordinates. -/
def measuredFoliationCoordinates (A : Finset S) (m : Thurston.MarkedStructure S) :
    MeasuredFoliation surfacePredicates (publicMarkedStructure m) (A : Set S) ≃ₜ
      {F : Thurston.SimpleClass A → ℝ≥0∞ // F ∈ Thurston.MF A ∧ Thurston.normSq m F ≠ ⊤} where
  toEquiv := (foliationCoordinates A).toEquiv.subtypeEquiv (fun F => by
    change (_ ∧ foliationNormSq surfacePredicates (publicMarkedStructure m) F ≠ ⊤) ↔
      (foliationCoordinates A F ∈ Thurston.MF A ∧ Thurston.normSq m (foliationCoordinates A F) ≠ ⊤)
    rw [foliationNormSq_eq_native A m]
    exact and_congr (foliationCoordinates_mem_MF A F) Iff.rfl)
  continuous_toFun := ((foliationCoordinates A).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((foliationCoordinates A).symm.continuous.comp continuous_subtype_val).subtype_mk _

section Native

open Thurston

abbrev baseMarkedPoint (A : Finset S) : Teich S (A : Set S) :=
  Quotient.mk _ (MarkedStructure.base S)

local notation "PBase" => publicMarkedStructure (MarkedStructure.base S)

variable (A : Finset S)
abbrev publicFoliations := MeasuredFoliation surfacePredicates PBase (A : Set S)

def publicNativeFoliationEquiv : publicFoliations A ≃ₜ FiniteMF (baseMarkedPoint A) :=
  measuredFoliationCoordinates A (MarkedStructure.base S)

end Native

end TranscendentalThurston

