module

public import Thurston.Teichmuller.GeodesicRayCoordinates
public import Thurston.Teichmuller.QuadDiffAreaCoordinates

@[expose] public section

/-! # Continuous unit-area initial differentials for the marked rays -/

open Set Filter Function Topology Metric LiZhongQC
open scoped Manifold ContDiff ENNReal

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

include hex in
/-- The dimension formula on the closed marked surface transfers to
its admissible differentials on the punctured surface. -/
theorem admissibleQDInterior_finrank_base :
    (Module.finrank ℝ D : ℤ) = 2 * (3 * (g : ℤ) - 3 + (A.card : ℤ)) := by
  let F := baseStructure S A hg
  let U := admissibleQDSpace F
  let L : U →ₗ[ℝ] D := ((pullbackQDLinear F).comp U.subtype).codRestrict D
    (fun q => Submodule.mem_map.2 ⟨q.1, q.2, rfl⟩)
  have hL : Bijective L := by
    constructor
    · intro q r hqr
      exact Subtype.ext ((admissibleQDInterior_holomorphic F).2 q.2 r.2
        (congrArg Subtype.val hqr))
    · intro r
      obtain ⟨q, hq, hr⟩ := Submodule.mem_map.1 r.2
      exact ⟨⟨q, hq⟩, Subtype.ext hr⟩
  have he := (LinearEquiv.ofBijective L hL).finrank_eq
  rw [← he]
  exact (admissibleQD_complex_finrank F hex).2

include hex in
/-- The nonexceptional cases other than the three-marked sphere have
a nonzero admissible direction. -/
theorem admissibleQDInterior_finrank_pos_base (hthree : ¬ (g = 0 ∧ A.card = 3)) :
    0 < Module.finrank ℝ D := by
  have hc : 3 < 3 * g + A.card := by
    by_cases h₀ : g = 0
    · have hcard : A.card ≠ 0 ∧ A.card ≠ 1 ∧ A.card ≠ 2 := by
        refine ⟨?_, ?_, ?_⟩ <;> intro h <;> exact hex (by simp [IsExceptionalType, h₀, h])
      have h₃ : A.card ≠ 3 := fun h => hthree ⟨h₀, h⟩
      omega
    · by_cases h₁ : g = 1
      · have ha : A.card ≠ 0 := fun h => hex (by simp [IsExceptionalType, h₁, h])
        omega
      · omega
  have h := admissibleQDInterior_finrank_base hg hex
  omega

/-- The actual geodesic rays have jointly continuous parameters and
continuously varying unit-area initial differentials. -/
theorem exists_continuous_unitArea_geodesic_rays
    (hthree : ¬ (g = 0 ∧ A.card = 3)) :
    ∃ (e : D ≃ₗ[ℝ] V) (o : T) (ray : Q → ℝ → T) (init : Q → V),
      Continuous (fun p : Q × ℝ => ray p.1 p.2) ∧ Continuous init ∧
      toLZTeich hg o = finiteTypeBaseClass hg A ∧
      (∀ q, quadDiffNorm (e.symm (init q)).1 = 1) ∧
      (∀ q, ray q 0 = o) ∧
      (∀ q a b, 0 ≤ a → 0 ≤ b → dist (ray q a) (ray q b) = |a - b|) ∧
      (∀ y, ∃ q, ray q (dist o y) = y) ∧
      ∀ (q : Q) t, 0 < t →
        ∃ (B : MarkedFiniteTypeRS (puncturedOpens A) g A.card 0) (f : puncturedOpens A ≃ₜ B.X.carrier)
          (r : B.X.carrier → ℂ → ℂ),
          Quot.mk _ B = toLZTeich hg (ray q t) ∧
          (B.marking : C(puncturedOpens A, B.X.carrier)).Homotopic f ∧
          IsTeichmullerMap f (e.symm (init q)).1 r (teichRayParameter t) := by
  let _ : SecondCountableTopology S := ChartedSpace.secondCountable_of_sigmaCompact ℂ S
  obtain ⟨e, o, ray, hc, ho, hbase, hgeod, honto, hrep⟩ :=
    exists_continuous_geodesic_rays_with_base hg hex (admissibleQDInterior_finrank_pos_base hg hex hthree)
  have hH (q : puncturedOpens A → ℂ → ℂ) (hq : q ∈ D) : IsHolQuadDiff q :=
    (admissibleQDInterior_holomorphic (baseStructure S A hg)).1 q hq
  have hfin (q : puncturedOpens A → ℂ → ℂ) (hq : q ∈ D) : quadDiffNorm q ≠ ⊤ :=
    quadDiffNorm_ne_top_of_admissible (baseStructure S A hg) hex hq
  obtain ⟨hnormCont, hnorm⟩ := continuous_unit_area_coordinates D e hH hfin
  have hne (q : Q) : (q : V) ≠ 0 := by
    have h := mem_sphere.1 q.2
    intro hz
    simp [hz] at h
  let init (q : Q) : V := (quadDiffNorm (e.symm (q : V)).1).toReal⁻¹ • (q : V)
  have hcont : Continuous init :=
    continuousOn_univ.1 (hnormCont.comp continuous_subtype_val.continuousOn (fun q _ => hne q))
  refine ⟨e, o, ray, init, hc, hcont, ho, fun q => hnorm q (hne q), hbase, hgeod, honto, ?_⟩
  intro q t ht
  obtain ⟨B, f, r, hB, hhom, hMap⟩ := hrep q t ht
  let a := (quadDiffNorm (e.symm (q : V)).1).toReal⁻¹
  have ha : 0 < a := by
    apply inv_pos.2
    exact ENNReal.toReal_pos (s26_quadDiffNorm_pos (hH _ (e.symm (q : V)).2) hMap.initial_ne)
      (hfin _ (e.symm (q : V)).2)
  have he : (e.symm (init q)).1 = ((a : ℝ) : ℂ) • (e.symm (q : V)).1 := by
    change (e.symm (a • (q : V))).1 = _
    rw [e.symm.map_smul]
    rfl
  refine ⟨B, f, ((a : ℝ) : ℂ) • r, hB, hhom, ?_⟩
  rw [he]
  exact s29_e12_teichMap_smul hMap ha

end Thurston.TeichM
