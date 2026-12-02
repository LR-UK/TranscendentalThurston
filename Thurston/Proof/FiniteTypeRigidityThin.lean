module

public import Thurston.Teichmuller.InfiniteDegreeFromFiniteCover
public import Thurston.Teichmuller.FiniteTypeParameters
public import Thurston.Teichmuller.FiniteTypeRegularCover
public import Thurston.Topology.TorusCoveringDomain
public import Thurston.Obstruction.SmallMarkedSphereDomain
public import Thurston.Teichmuller.RealisationUniqueness
public import Thurston.Teichmuller.ThreeMarkedUniqueness
public import Thurston.Teichmuller.RegularComponents

@[expose] public section

/-! # Finite-type pullback and marked rigidity -/

open Set Function Filter Topology SurfaceDynamics LiZhongQC
open scoped Manifold ContDiff
noncomputable section
namespace Thurston.TeichM

open LZBridge
universe u

variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S]
  [CompactSpace S] [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  {A : Finset S} {g : ℕ} {f : LocalMap S}

omit [SecondCountableTopology S] in
/-- A proper nonempty finite-type domain with a finite forward marking
is of nonexceptional marked type. On a sphere an infinite covering of
the regular target requires three marks. A proper torus domain cannot
cover an unmarked torus. -/
theorem nonexceptional_type_of_finiteType_infinite_fibres
    (hg : HasGenus S g) (hf : Continuous f.map)
    (hDom : (f.source : Set S).Nonempty) (hProper : (f.source : Set S) ≠ univ)
    (hSing : f.singularValues ⊆ (A : Set S))
    (hForward : ∀ x : f.source, (x : S) ∈ (A : Set S) → f.map x ∈ (A : Set S))
    (hIso : ∀ x ∈ (f.source : Set S), f.totalize x ∈ (A : Set S) →
      ∀ᶠ z in 𝓝[≠] x, z ∈ regDomain f (A : Set S))
    (hI : ∀ x₀ ∈ (f.source : Set S), ∀ y ∉ (A : Set S),
      {x | x ∈ connectedComponentIn (f.source : Set S) x₀ ∧ f.totalize x = y}.Infinite)
    (m : MarkedStructure S) (hm : IsMarkedPullback f (MarkedStructure.base S) m) :
    ¬ IsExceptionalType g A.card 0 := by
  classical
  have : ConnectedSpace m.carrier := m.marking.surjective.connectedSpace m.marking.continuous
  have : CompactSpace m.carrier := m.marking.compactSpace
  have : T2Space m.carrier := m.marking.t2Space
  have hGenus : HasGenus m.carrier g :=
    hasGenus_of_homeomorph hg (X := closedRS m.carrier) m.marking
  obtain ⟨U, p, hSub, hDis, hC, hP, hRead, hInf⟩ :=
    exists_holomorphic_regular_component hf hSing hForward hIso hI hDom m hm
  have hU : (U : Set m.carrier) ≠ univ := by
    intro hFull
    apply hProper
    apply eq_univ_of_univ_subset
    intro x _
    have hx : m.marking x ∈ (U : Set m.carrier) := by simp [hFull]
    exact m.marking.injective.mem_set_image.mp (hSub hx)
  have hG : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (f.totalize ∘ m.marking.symm) U := hm.1.mono hSub
  intro hEx
  have hCases : (g = 0 ∧ A.card ≤ 2) ∨ (g = 1 ∧ A.card = 0) := by
    have hEuler : ¬ (0 : ℤ) < 2 * g - 2 + A.card :=
      fun h => (not_isExceptionalType_iff_positive_euler_defect g A.card).mpr h hEx
    omega
  rcases hCases with ⟨rfl, hN⟩ | ⟨rfl, hN⟩
  · let B := A.image m.marking
    have hCard : B.card = A.card := Finset.card_image_of_injective A m.marking.injective
    have hDis' : Disjoint (U : Set m.carrier) (B : Set m.carrier) := by
      simpa only [B, Finset.coe_image] using hDis
    have hThree := three_le_card_of_genus_zero_infinite_cover hg hGenus A B hCard U hU hDis' hC
      hG hP hRead hInf
    omega
  · have hEmpty : A = ∅ := Finset.card_eq_zero.mp hN
    subst A
    let e : puncturedOpens (∅ : Finset S) ≃ₜ S :=
      (Homeomorph.setCongr (by ext x; simp [puncturedOpens])).trans (Homeomorph.Set.univ S)
    have hp' : IsCoveringMap (fun z => (p z : S)) := hP.homeomorph_comp e
    have hhol' : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z : U => (p z : S)) := by
      rw [show (fun z : U => (p z : S)) = fun z : U => f.totalize (m.marking.symm z) from funext hRead]
      intro z
      exact ((hG z z.2).mdifferentiableAt (U.isOpen.mem_nhds z.2)).comp z
        ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
    exact hU (eq_univ_of_torus_covering_domain hg hGenus U hC.nonempty hp' hhol')

omit [SecondCountableTopology S] in
/-- Pullback hypotheses and infinite regular fibres from the finite-type assumptions. -/
theorem exists_finiteType_pullback_hyp
    (hg : HasGenus S g) (hf : Continuous f.map) (hOpen : IsOpenMap f.map)
    (hDom : (f.source : Set S).Nonempty) (hProper : (f.source : Set S) ≠ univ)
    (hRem : HasNoIsolatedRemovableSingularities f.source f.totalize)
    (hSing : f.singularValues ⊆ (A : Set S))
    (hForward : ∀ x : f.source, (x : S) ∈ (A : Set S) → f.map x ∈ (A : Set S))
    {K : ℝ} (hK : 1 ≤ K) (hQC : IsLocallyKQCOn K f.totalize (regDomain f (A : Set S)))
    (hDisc : ∀ x ∈ (f.source : Set S), ∀ᶠ z in 𝓝[≠] x, f.totalize z ≠ f.totalize x)
    : ∃ (_ : ¬ IsExceptionalType g A.card 0) (_ : PullbackHyp (A : Set S) f),
        ∀ x₀ ∈ (f.source : Set S), ∀ y ∉ (A : Set S),
          {x | x ∈ connectedComponentIn (f.source : Set S) x₀ ∧ f.totalize x = y}.Infinite := by
  have hIso (x : S) (hx : x ∈ (f.source : Set S)) (_ : f.totalize x ∈ (A : Set S)) :
      ∀ᶠ z in 𝓝[≠] x, z ∈ regDomain f (A : Set S) :=
    eventually_regDomain_of_discrete_fibres hf A hx (hDisc x hx)
  obtain ⟨m, hm⟩ := exists_isMarkedPullback A.finite_toSet.isClosed f hf hK hQC hIso
    (MarkedStructure.base S)
  have hI := infinite_fibres_of_finiteType_cover hf hProper hRem hSing hIso m hm
  have hHex := nonexceptional_type_of_finiteType_infinite_fibres hg hf hDom hProper hSing hForward hIso hI m hm
  have h := PullbackHyp.of_nonexceptional hg hHex hf hOpen hSing hForward ⟨K, hK, hQC⟩ hIso
  exact ⟨hHex, h, hI⟩

/-- Rigidity for finite-type maps. This theorem uses the finite-cover
argument and strict pullback contraction, independently of the classical
surface hypotheses for the existence criterion. -/
theorem marked_finiteType_thurston_rigidity
    (hg : HasGenus S g) (hf : Continuous f.map) (hOpen : IsOpenMap f.map)
    (hDom : (f.source : Set S).Nonempty) (hProper : (f.source : Set S) ≠ univ)
    (hRem : HasNoIsolatedRemovableSingularities f.source f.totalize)
    (hSing : f.singularValues ⊆ (A : Set S))
    (hForward : ∀ x : f.source, (x : S) ∈ (A : Set S) → f.map x ∈ (A : Set S))
    {K : ℝ} (hK : 1 ≤ K) (hQC : IsLocallyKQCOn K f.totalize (regDomain f (A : Set S)))
    (hDisc : ∀ x ∈ (f.source : Set S), ∀ᶠ z in 𝓝[≠] x, f.totalize z ≠ f.totalize x)
    : ∀ R₁ R₂ : HolomorphicRealisation f (A : Set S),
        ∃! c : R₁.carrier ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ R₂.carrier,
          IsotopicToIdRel (A : Set S) ((R₁.markTarget.trans c.toHomeomorph).trans R₂.markTarget.symm) ∧
          (∀ u, R₂.markSource.symm (c u) ∈ (f.source : Set S) ↔
            R₁.markSource.symm u ∈ (f.source : Set S)) ∧
          ∀ u, R₁.markSource.symm u ∈ (f.source : Set S) →
            R₂.markTarget (f.totalize (R₂.markSource.symm (c u))) =
              c (R₁.markTarget (f.totalize (R₁.markSource.symm u))) := by
  obtain ⟨hHex, h, hI⟩ := exists_finiteType_pullback_hyp hg hf hOpen hDom hProper
    hRem hSing hForward hK hQC hDisc
  by_cases hthree : g = 0 ∧ A.card = 3
  · have hg₀ : HasGenus S 0 := hthree.1 ▸ hg
    exact existsUnique_marked_biholomorphism_of_realisations_three_marks hg₀ hthree.2 h
  obtain ⟨x₀, y, hy, hinf⟩ := exists_infinite_fibre_in_regular_component_of_islands h.continuous
    A.finite_toSet.isClosed h.isolated hI hDom
  exact existsUnique_marked_biholomorphism_of_realisations hg hHex h hy hinf

end Thurston.TeichM

