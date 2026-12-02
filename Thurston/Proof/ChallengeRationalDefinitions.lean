module

public import Thurston.Proof.ChallengeObstructionAdapter
public import Thurston.Proof.ChallengeOrbitAndLiftBridge
public import Thurston.Obstruction.TopologicalRationalThurston
public import Thurston.Obstruction.TopologicalSphereModelOrientation
public import Thurston.Obstruction.FourMarkPreimages
public import Thurston.Topology.ThreeMarkedCurves

@[expose] public section

open Set Function Topology Thurston LiZhongQC TauCeti TauCeti.RiemannSurface
open scoped Manifold ContDiff MatrixGroups

noncomputable section
namespace TranscendentalThurston

local instance challengeRationalDefinitionsSphereChartedSpace : ChartedSpace ℂ (OnePoint ℂ) := OnePoint.instChartedSpace
local notation "Sphere" => OnePoint ℂ

theorem rationalRealisation_iff_native (F : RatFunc ℂ) (f : Sphere → Sphere) (A : Set Sphere) :
    IsRationalRealisation F f A ↔
      Thurston.IsTopologicalRationalRealisation (Thurston.totalSphereLocalMap f) A F := by
  simp only [IsRationalRealisation, Thurston.IsTopologicalRationalRealisation,
    Thurston.totalSphereLocalMap_totalize, isotopicRel_iff, positiveSphereHomeomorph_iff]

theorem orbifoldSignature2222_iff_native (f : Sphere → Sphere) (d : Sphere → ℕ) :
    HasOrbifoldSignature2222 f d ↔ Thurston.HasOrbifoldSignature2222 f d := by
  have h (x : Sphere) :
      (∃ y : Sphere, 1 < d y ∧ ∃ n : ℕ, 0 < n ∧ f^[n] y = x) ↔
        Thurston.IsPostcriticalPoint f d x := by
    constructor
    · rintro ⟨y, h, n, hn, hx⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
      exact ⟨y, k, h, by simpa only [iterate_succ_apply] using hx⟩
    · rintro ⟨y, n, hy, hx⟩
      exact ⟨y, hy, n + 1, Nat.succ_pos n, by simpa only [iterate_succ_apply] using hx⟩
  simp only [HasOrbifoldSignature2222, Thurston.HasOrbifoldSignature2222, h]

theorem positiveLocalWinding_iff_native (f : Sphere → Sphere) (x : Sphere) :
    HasPositiveLocalWinding f x ↔ Thurston.HasPositiveLocalWinding f x := Iff.rfl

/-- There is no essential curve, and therefore no obstruction, on a
marked sphere with at most three marks. -/
theorem no_obstruction_sphere_at_most_three_marks (f : Sphere → Sphere) (A : Finset Sphere)
    (hPos : 0 < A.card) (hSmall : A.card ≤ 3) :
    ¬ HasThurstonObstruction univ (A : Set Sphere) f := by
  intro h
  obtain ⟨n, Γ, hE, -, -, -, hR⟩ := h
  let hg := hasGenus_zero_of_homeomorph_onePoint_complex (Homeomorph.refl Sphere)
  letI : IsEmpty (Thurston.CurveRep A) :=
    Thurston.isEmpty_curveRep_of_genus_zero_at_most_three_marks hg hPos hSmall
  have hn : n = 0 := by
    by_contra h
    let i : Fin n := ⟨0, Nat.pos_of_ne_zero h⟩
    exact isEmptyElim (toNativeCurve A ⟨Γ i, hE i⟩)
  subst n
  have hz : spectralRadius ℂ (A := Matrix (Fin 0) (Fin 0) ℂ)
      (fun i j => ((transitionEntry (univ : Set Sphere) f (Γ i) (Γ j)).toReal : ℂ)) = 0 :=
    spectrum.SpectralRadius.of_subsingleton _
  exact (not_le_of_gt zero_lt_one) (hR.trans_eq hz)

end TranscendentalThurston

