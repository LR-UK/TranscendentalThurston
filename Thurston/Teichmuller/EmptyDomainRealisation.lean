module

public import Thurston.Teichmuller.Realisation
public import Thurston.Teichmuller.WeylDescent
public import Thurston.Obstruction.LevySpectral

@[expose] public section

/-! # The empty-domain branch of the connected Thurston theorem -/

open Set SurfaceDynamics
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

universe u

variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  {f : LocalMap S}

/-- With empty domain the identity markings realise the map, relative to
every specified set of marks. -/
theorem nonempty_holomorphicRealisation_of_empty_domain
    (hf : (f.source : Set S) = ∅) (A : Set S) :
    Nonempty (HolomorphicRealisation f A) := by
  let e := Homeomorph.refl S
  refine ⟨{
    carrier := S
    markTarget := e
    markSource := e
    markTarget_qc := isQuasiconformal_refl
    markSource_qc := isQuasiconformal_refl
    isotopic := (IsotopicToIdRel.refl A).congr (fun _ => rfl)
    holomorphic := by simp [hf]
    conformal := ?_ }⟩
  intro x
  exact isConformalAEOnPlane_of_differentiableOn (isOpen_localDomain e.continuous x)
    (differentiableOn_id.congr (localExpr_refl_eqOn x)) _

/-- The source markings of two realisations of an empty-domain map induce
a biholomorphism between the realising surfaces. The conjugacy condition
on the empty realised domains is vacuous. -/
theorem exists_biholomorphism_of_empty_domain_realisations
    {A : Set S} (hf : (f.source : Set S) = ∅) (R₁ R₂ : HolomorphicRealisation f A) :
    ∃ e : R₁.carrier ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ R₂.carrier,
      ∀ x, e (R₁.markSource x) = R₂.markSource x := by
  let c := R₁.markSource.symm.trans R₂.markSource
  have hqc : IsQuasiconformal c := by
    obtain ⟨K₁, hK₁⟩ := R₁.markSource_qc
    obtain ⟨K₂, hK₂⟩ := R₂.markSource_qc
    exact ⟨K₁ * K₂, hK₁.symm.trans hK₂⟩
  obtain ⟨e, he⟩ := weylDescentProperty S R₁.carrier R₂.carrier R₁.markSource R₂.markSource
    (f.source : Set S) ∅ c R₁.markSource_qc R₂.markSource_qc R₁.conformal R₂.conformal hqc
    isOpen_empty (fun _ hy => False.elim hy) (fun _ _ => rfl) (by simp [hf])
  exact ⟨e, fun x => by simp [he, c]⟩

variable [T2Space S] {A : Finset S}
  (hA : ∀ x : f.source, (x : S) ∈ (A : Set S) → f.map x ∈ (A : Set S))

/-- There are no one-step lifts when the source is empty, so every
geometric Thurston matrix is zero. -/
theorem thurstonMatrix_eq_zero_of_empty_domain
    (hf : (f.source : Set S) = ∅) {I : Type*} (c : I → CurveRep A) :
    thurstonMatrix hA c = 0 := by
  have hdom : f.regularIterateDomain (A : Set S) 1 = ∅ := by
    ext x
    simp [LocalMap.regularIterateDomain, LocalMap.iterateDomain_one, hf]
  ext i j
  letI : IsEmpty (GeometricLiftsInClass hA 1 (c i) (c j)) := ⟨fun L => by
    exact (Set.eq_empty_iff_forall_notMem.1 hdom) _ (L.1.choose.loop 1).2⟩
  simp [thurstonMatrix, thurstonMatrixExtended]

/-- In the empty-domain case no marked family has leading eigenvalue
at least one. -/
theorem not_one_le_spectralRadius_of_empty_domain
    (hf : (f.source : Set S) = ∅) {I : Type*} [Fintype I] [DecidableEq I] (c : I → CurveRep A) :
    ¬ 1 ≤ spectralRadius ℂ ((thurstonMatrix hA c).map (↑) : Matrix I I ℂ) := by
  rw [thurstonMatrix_eq_zero_of_empty_domain hA hf]
  have hz : ((0 : Matrix I I ℝ).map (↑) : Matrix I I ℂ) = 0 := by ext; simp
  rw [hz, spectrum.spectralRadius_zero]
  exact not_le_of_gt zero_lt_one

end Thurston
