module

public import Thurston.Teichmuller.RealisationRayCriterion
public import Thurston.Teichmuller.EmptyDomainRealisation
public import Thurston.Obstruction.GeometricMatrix

@[expose] public section

/-! # The connected Thurston criterion from the ray and extraction results -/

open Set SurfaceDynamics LiZhongQC
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

universe u

variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S} {g : ℕ} {f : LocalMap S}

/-- A finite stable multicurve whose geometric Thurston matrix has
leading eigenvalue at least one. The reciprocal-degree entries must be finite. -/
def HasThurstonObstruction
    (hA : ∀ x : f.source, (x : S) ∈ (A : Set S) → f.map x ∈ (A : Set S)) : Prop :=
  ∃ (ι : Type u) (F : Fintype ι) (d : DecidableEq ι) (c : ι → CurveRep A),
    letI : Fintype ι := F
    letI : DecidableEq ι := d
    IsStableCurveFamily hA c ∧ (∀ i j, thurstonMatrixExtended hA c i j ≠ ⊤) ∧
      1 ≤ spectralRadius ℂ ((thurstonMatrix hA c).map (↑) : Matrix ι ι ℂ)

/-- The connected criterion for an empty domain, with the same geometric
obstruction predicate as in the nonempty case. -/
theorem nonempty_holomorphicRealisation_iff_no_thurstonObstruction_of_empty_domain
    (hf : (f.source : Set S) = ∅)
    (hA : ∀ x : f.source, (x : S) ∈ (A : Set S) → f.map x ∈ (A : Set S)) :
    Nonempty (HolomorphicRealisation f (A : Set S)) ↔ ¬ HasThurstonObstruction hA := by
  apply iff_of_true (nonempty_holomorphicRealisation_of_empty_domain hf _)
  rintro ⟨ι, F, d, c, -, -, hρ⟩
  letI : Fintype ι := F
  letI : DecidableEq ι := d
  exact not_one_le_spectralRadius_of_empty_domain hA hf c hρ

namespace TeichM

/-- Once the two geometric extraction results and the weighted-multicurve
converse have been supplied, the actual marked ray dichotomy gives the
connected realisation criterion. The hypotheses distinguish the cylinder
and cylinder-free cases of the manuscript. -/
theorem nonempty_holomorphicRealisation_iff_no_thurstonObstruction_of_extraction
    (hg : HasGenus S g) (hex : ¬ IsExceptionalType g A.card 0)
    (h : PullbackHyp (A : Set S) f) {x₀ y : S} (hy : y ∉ (A : Set S))
    (hinf : {x | x ∈ connectedComponentIn (regDomain f (A : Set S)) x₀ ∧
      f.totalize x = y}.Infinite)
    {M Q : Type*} [TopologicalSpace M] [FirstCountableTopology M] [TopologicalSpace Q]
    [CompactSpace Q] [FirstCountableTopology Q] {o : TeichM S A hg hex}
    (F : FoliationData (TeichM S A hg hex) M Q o)
    (HasCylinder : Q → Prop)
    (hCylinder : ∀ q B, 0 ≤ B → F.IsObstruction (pullbackM hg hex h) q B →
      HasCylinder q → HasThurstonObstruction h.forward)
    (hNoCylinder : ∀ q B, 0 ≤ B → F.IsObstruction (pullbackM hg hex h) q B →
      ¬ HasCylinder q → HasThurstonObstruction h.forward)
    (hConverse : HasThurstonObstruction h.forward →
      ∃ q B, 0 ≤ B ∧ F.IsObstruction (pullbackM hg hex h) q B) :
    Nonempty (HolomorphicRealisation f (A : Set S)) ↔ ¬ HasThurstonObstruction h.forward := by
  rw [nonempty_holomorphicRealisation_iff_no_generalised_obstruction hg hex h hy hinf F]
  constructor
  · exact fun hNo hOrd => hNo (hConverse hOrd)
  · rintro hNo ⟨q, B, hB, hq⟩
    by_cases hc : HasCylinder q
    · exact hNo (hCylinder q B hB hq hc)
    · exact hNo (hNoCylinder q B hB hq hc)

end TeichM
end Thurston
