module

public import Thurston.Obstruction.ClassicalRationalThurston
public import Thurston.Obstruction.TwoMarkedRationalConjugacy
public import Thurston.Teichmuller.DiscreteMarkedPullbackHyp
public import Thurston.Teichmuller.FiniteTypeParameters

@[expose] public section

/-! # The marked rational Thurston theorem at every marking size -/

open Set Function Filter Topology SurfaceDynamics LiZhongQC TauCeti TauCeti.RiemannSurface
open scoped Manifold ContDiff Matrix MatrixGroups
noncomputable section
namespace Thurston.TeichM

local instance instChartedSpaceComplexOnePointRationalAllMarkings :
    ChartedSpace ℂ (OnePoint ℂ) := OnePoint.instChartedSpace

variable {S : Type} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  {f : LocalMap S} {A : Finset S}

/-- The marked rational Thurston criterion for the quasiregular
representative of a sphere branched cover of degree at least two.
The two-mark case uses the independent holomorphic coordinates.
The shared surface geometry is needed in the nonexceptional cases. -/
theorem marked_rational_thurston_of_classical_geometry
    (hg : HasGenus S 0) (hf : Continuous f.map) (ho : IsOpenMap f.map)
    (hFull : (f.source : Set S) = univ)
    (hVal : ∃ x y, f.totalize x ≠ f.totalize y) (hNi : ¬ Injective f.totalize)
    (hSing : f.singularValues ⊆ (A : Set S))
    (hForward : ∀ x : f.source, (x : S) ∈ (A : Set S) → f.map x ∈ (A : Set S))
    {K : ℝ} (hK : 1 ≤ K) (hQC : IsLocallyKQCOn K f.totalize (regDomain f (A : Set S)))
    (hDisc : ∀ x ∈ (f.source : Set S), ∀ᶠ z in 𝓝[≠] x, f.totalize z ≠ f.totalize x)
    (e : S → ℕ) (hLocal : ∀ x, IsLocalPowerAt f.totalize x (e x))
    (hBranch : ∀ x, 1 < e x → f.totalize x ∈ A)
    (hOrb : ¬ HasOrbifoldSignature2222 f.totalize e)
    (hGeom : ∀ hex : ¬ IsExceptionalType 0 A.card 0, MarkedThurstonGeometry hg hex) :
    ((∃ F : RatFunc ℂ, IsMarkedRationalRealisation f (A : Set S) F) ↔
      ¬ HasThurstonObstruction hForward) ∧
    ∀ {F₁ F₂ : RatFunc ℂ},
      IsMarkedRationalRealisation f (A : Set S) F₁ →
      IsMarkedRationalRealisation f (A : Set S) F₂ →
      ∃ C : GL (Fin 2) ℂ, ∀ z : OnePoint ℂ,
        MeromorphicFunction.ratFuncEquiv F₂ (C • z) =
          C • MeromorphicFunction.ratFuncEquiv F₁ z := by
  have hIso (x : S) (hx : x ∈ (f.source : Set S)) (_ : f.totalize x ∈ (A : Set S)) :
      ∀ᶠ z in 𝓝[≠] x, z ∈ regDomain f (A : Set S) :=
    eventually_regDomain_of_discrete_fibres hf A hx (hDisc x hx)
  obtain ⟨m, hm⟩ := exists_isMarkedPullback A.finite_toSet.isClosed f hf hK hQC hIso
    (MarkedStructure.base S)
  obtain ⟨α, β, G, hα, hβ, hRead, hDegree⟩ :=
    exists_qc_sphere_coordinates_of_total_straightening hg hFull hVal hNi m hm
  have hB := branchValues_subset_of_marked_sphere_coordinates hLocal hBranch hRead
  have hNcard : (α '' (A : Set S)).ncard = A.card := by
    rw [Set.ncard_image_of_injective _ α.injective, Set.ncard_coe_finset]
  have hTwo : 2 ≤ A.card := by
    rw [← hNcard]
    exact (two_le_ncard_branchValues_of_degree G hDegree).trans
      (Set.ncard_le_ncard hB (A.finite_toSet.image α))
  by_cases hA : A.card = 2
  · have hNo := no_thurstonObstruction_of_two_marks hg hA hForward
    have hReal := exists_marked_rational_realisation_of_two_marks hA α β hα hβ G hRead
    refine ⟨⟨fun _ => hNo, fun _ => hReal⟩, fun h₁ h₂ => ?_⟩
    exact exists_moebius_conjugacy_of_two_marked_rational_realisations hA hFull hForward
      hVal hNi hLocal hBranch h₁ h₂
  · have hHex : ¬ IsExceptionalType 0 A.card 0 :=
      (not_isExceptionalType_iff_positive_euler_defect 0 A.card).mpr (by omega)
    have h := PullbackHyp.of_nonexceptional hg hHex hf ho hSing hForward ⟨K, hK, hQC⟩ hIso
    refine ⟨exists_marked_rational_iff_no_thurstonObstruction_of_classical_surface_geometry
      hg hHex h hFull hVal hNi e hLocal hBranch hOrb (hGeom hHex), ?_⟩
    intro F₁ F₂ h₁ h₂
    exact exists_moebius_conjugacy_of_marked_rational_realisations hg hHex h hFull
      hVal hNi e hLocal hBranch hOrb h₁ h₂

end Thurston.TeichM

