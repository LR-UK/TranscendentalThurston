module

public import Thurston.Obstruction.TotalSphereModel
public import Thurston.Obstruction.FiniteSphereFibreBound
public import Jacobians.MappingDegree.PathConnectedComplFinite

@[expose] public section

/-! # The common finite-degree level for the four-pole cap argument -/

open Set Function Topology SurfaceDynamics LiZhongQC TauCeti TauCeti.RiemannSurface
open scoped Manifold ContDiff
noncomputable section
namespace Thurston

universe u

local instance rationalCapDepthSphereChartedSpace : ChartedSpace ℂ (OnePoint ℂ) :=
  OnePoint.instChartedSpace

variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S} {f : LocalMap S}

/-- The actual total marked iterate is a covering off the marks
and has finite fibres. -/
theorem total_marked_iterate_coveringOn_compl
    (hg : HasGenus S 0) (hex : ¬ IsExceptionalType 0 A.card 0)
    (h : PullbackHyp (A : Set S) f) (hFull : (f.source : Set S) = univ)
    (hFin : ∀ y, (f.totalize ⁻¹' {y}).Finite) (m : ℕ) :
    IsCoveringMapOn (f.totalize^[m]) ((A : Set S)ᶜ) := by
  let F := iterateLocalMap f h.continuous m
  have hF : (F.source : Set S) = univ := iterateLocalMap_source_eq_univ hFull h.continuous
  have hFt : F.totalize = f.totalize^[m] := iterateLocalMap_totalize hFull h.continuous
  let H : PullbackHyp (A : Set S) F := h.iterate_total hg hex hFull hFin m
  let E : S ≃ₜ F.source := (Homeomorph.Set.univ S).symm.trans (Homeomorph.setCongr hF.symm)
  have hCov : IsCoveringMapOn F.map ((A : Set S)ᶜ) :=
    F.isCoveringMapOn_compl_singularValues.mono (compl_subset_compl.2 H.singularValues)
  have he : F.map ∘ E = f.totalize^[m] := by
    funext x
    rw [← hFt]
    have hx : x ∈ F.source := (E x).2
    exact (F.totalize_eq hx).symm
  exact he ▸ hCov.comp_homeomorph E

/-- One and the same iterate supplies the four-mark statement, its
regular covering, and the finite-sheet bound. Its degree comes from a
holomorphic sphere model and the ramification is read in the original marking. -/
theorem exists_rational_cap_depth_of_total_sphere
    (hg : HasGenus S 0) (hex : ¬ IsExceptionalType 0 A.card 0)
    (h : PullbackHyp (A : Set S) f) (hFull : (f.source : Set S) = univ)
    (hValues : ∃ x y, f.totalize x ≠ f.totalize y) (hni : ¬ Injective f.totalize)
    (e : S → ℕ) (hlocal : ∀ x, IsLocalPowerAt f.totalize x (e x))
    (hbranch : ∀ x, 1 < e x → f.totalize x ∈ A)
    (horb : ¬ HasOrbifoldSignature2222 f.totalize e) :
    ∃ d m : ℕ, 2 ≤ d ∧ 0 < m ∧
      (∀ k y, ((f.totalize^[k]) ⁻¹' {y}).Finite ∧ ((f.totalize^[k]) ⁻¹' {y}).ncard ≤ d ^ k) ∧
      IsCoveringMapOn (f.totalize^[m]) ((A : Set S)ᶜ) ∧
      (∀ B : Finset S, B ⊆ A → B.card = 4 →
        ∃ a ∈ B, ∃ x : S, x ∉ A ∧ f.totalize^[m] x = a ∧ UnramifiedAlong f.totalize e m x) := by
  obtain ⟨α, β, G, hEq, hd⟩ := exists_sphere_model_of_total_marked_pullback hg h hFull hValues hni
  have hfwd : ∀ x ∈ A, f.totalize x ∈ A := by
    intro x hx
    have hxF : x ∈ f.source := by
      change x ∈ (f.source : Set S)
      rw [hFull]
      exact mem_univ x
    rw [f.totalize_eq hxF]
    exact h.forward ⟨x, hxF⟩ hx
  obtain ⟨m, hm, hFour⟩ := exists_unramified_preimage_outside_marks_of_four_of_sphere_model
    f.totalize e hlocal α β G hEq A hd hfwd hbranch horb
  have hStep := finite_and_ncard_fibre_le_degree_of_sphere_model α β G hEq
  have hFin (y : S) := (hStep y).1
  refine ⟨degree G, m, hd, hm, fun k y => ⟨?_, ?_⟩,
    total_marked_iterate_coveringOn_compl hg hex h hFull hFin m, hFour⟩
  · exact finite_preimage_iterate_of_finite_fibres hFin (finite_singleton y) k
  · exact ncard_iterate_fibre_le_pow_of_fibre_bound hFin (fun z => (hStep z).2) k y

/-- The regular source of a finite iterate of a total sphere cover is
connected, so the placed cover of a monodromy-generating core contains
every inverse sheet. Nonemptiness follows from any chosen inverse sheet. -/
theorem isPathConnected_regular_source_of_finite_iterate
    (f : S → S) (hFin : ∀ y, (f ⁻¹' {y}).Finite) (A : Finset S) (m : ℕ)
    (hNonempty : ((f^[m]) ⁻¹' ((A : Set S)ᶜ)).Nonempty) :
    IsPathConnected ((f^[m]) ⁻¹' ((A : Set S)ᶜ)) := by
  rw [preimage_compl] at hNonempty ⊢
  exact Jacobians.Discharge.Manifold.isPathConnected_compl_finite_of_connected_chartedSpace_complex
    (finite_preimage_iterate_of_finite_fibres hFin A.finite_toSet m) hNonempty

end Thurston