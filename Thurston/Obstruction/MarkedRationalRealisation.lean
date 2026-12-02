module

public import Thurston.Obstruction.TotalSphereModel
public import TauCeti.Analysis.Complex.RiemannSurface.RationalFunction

@[expose] public section

/-! # Reading a marked total sphere realisation as a rational function -/

open Set Function SurfaceDynamics LiZhongQC TauCeti.RiemannSurface
open scoped Manifold ContDiff
noncomputable section
namespace Thurston

local instance markedRationalRealisationSphereChartedSpace : ChartedSpace ℂ (OnePoint ℂ) :=
  OnePoint.instChartedSpace

variable {S : Type} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Set S} {f : LocalMap S}

/-- A rational function on the Riemann sphere in quasiconformal coordinates
whose source and target markings agree up to isotopy relative to the marks. -/
def IsMarkedRationalRealisation (f : LocalMap S) (A : Set S) (F : RatFunc ℂ) : Prop :=
  ∃ α β : S ≃ₜ OnePoint ℂ,
    IsQuasiconformal α ∧ IsQuasiconformal β ∧ IsotopicToIdRel A (β.trans α.symm) ∧
      ∀ x, MeromorphicFunction.ratFuncEquiv F (β x) = α (f.totalize x)

/-- On a closed marked sphere, the intrinsic holomorphic model yields an actual
rational function on the Riemann sphere in a common conformal coordinate. -/
theorem HolomorphicRealisation.exists_marked_rational_realisation
    (R : HolomorphicRealisation f A) (hg : HasGenus S 0)
    (hFull : (f.source : Set S) = univ)
    (hValues : ∃ x y, f.totalize x ≠ f.totalize y) :
    ∃ F : RatFunc ℂ, IsMarkedRationalRealisation f A F := by
  let _ : T2Space R.carrier := R.markTarget.t2Space
  let _ : ConnectedSpace R.carrier := R.markTarget.surjective.connectedSpace R.markTarget.continuous
  let _ : CompactSpace R.carrier := R.markTarget.compactSpace
  have hGenus : HasGenus R.carrier 0 :=
    hasGenus_of_homeomorph hg (X := LZBridge.closedRS R.carrier) R.markTarget
  obtain ⟨c⟩ := exists_biholomorphic_sphere_of_hasGenus_zero hGenus
  let α := R.markTarget.trans c.toHomeomorph
  let β := R.markSource.trans c.toHomeomorph
  let G := α ∘ f.totalize ∘ β.symm
  have hG' : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (R.markTarget ∘ f.totalize ∘ R.markSource.symm) := by
    have h := R.holomorphic
    rwa [hFull, Set.image_univ_of_surjective R.markSource.surjective, mdifferentiableOn_univ] at h
  have hG : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G :=
    (c.contMDiff.mdifferentiable (by simp)).comp
      (hG'.comp (c.symm.contMDiff.mdifferentiable (by simp)))
  have hGx (x : S) : G (β x) = α (f.totalize x) := by
    change α (f.totalize (β.symm (β x))) = _
    rw [β.symm_apply_apply]
  have hG₀ : G ≠ fun _ => OnePoint.infty := by
    obtain ⟨x, y, hxy⟩ := hValues
    intro h
    have he : G (β x) = G (β y) := by simp [h]
    rw [hGx, hGx] at he
    exact hxy (α.injective he)
  let Q : MeromorphicFunction (OnePoint ℂ) := ⟨G, hG, hG₀⟩
  let F := MeromorphicFunction.ratFuncEquiv.symm Q
  have hC : IsQuasiconformal c.toHomeomorph := ⟨1, isKQuasiconformal_one_of_biholomorph c⟩
  have hIso : IsotopicToIdRel A (β.trans α.symm) := R.isotopic.congr fun x => by
    change R.markTarget.symm (R.markSource x) =
      R.markTarget.symm (c.symm (c (R.markSource x)))
    rw [c.symm_apply_apply]
  refine ⟨F, α, β, R.markTarget_qc.trans hC, R.markSource_qc.trans hC, hIso, ?_⟩
  intro x
  rw [show MeromorphicFunction.ratFuncEquiv F = Q from
    MeromorphicFunction.ratFuncEquiv.apply_symm_apply Q]
  exact hGx x

/-- Conversely, total marked rational coordinates give an intrinsic
holomorphic realisation with the same rational map on the sphere. -/
def IsMarkedRationalRealisation.toHolomorphicRealisation
    {F : RatFunc ℂ} (h : IsMarkedRationalRealisation f A F)
    (hFull : (f.source : Set S) = univ) : HolomorphicRealisation f A := by
  classical
  let α := Classical.choose h
  let β := Classical.choose (Classical.choose_spec h)
  have hMarks := Classical.choose_spec (Classical.choose_spec h)
  have hα := hMarks.1
  have hβ := hMarks.2.1
  have hIso := hMarks.2.2.1
  have hF := hMarks.2.2.2
  let Q : MeromorphicFunction (OnePoint ℂ) := MeromorphicFunction.ratFuncEquiv F
  refine ⟨OnePoint ℂ, α, β, hα, hβ, hIso, ?_, ?_⟩
  · have he : (α ∘ f.totalize ∘ β.symm) = ⇑Q := by
      funext y
      have hy := hF (β.symm y)
      rw [β.apply_symm_apply] at hy
      exact hy.symm
    rw [he]
    exact Q.mdifferentiable.mdifferentiableOn
  · rw [hFull, compl_univ]
    obtain ⟨K, hK⟩ := hβ
    intro x
    obtain ⟨hΩ, _, D, hWeak, _, _⟩ := isQuasiregularOn_of_isKQC (hK.2 x)
    exact ⟨hΩ, D, hWeak, by simp⟩

omit [T2Space S] [ConnectedSpace S] [CompactSpace S] [IsManifold 𝓘(ℂ) ω S] in
/-- The round-sphere coordinate of the intrinsic model evaluates the
same rational function at every point. -/
theorem IsMarkedRationalRealisation.exists_intrinsic_model_with_expression
    {F : RatFunc ℂ} (h : IsMarkedRationalRealisation f A F)
    (hFull : (f.source : Set S) = univ) :
    ∃ (R : HolomorphicRealisation f A) (c : R.carrier ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ),
      ∀ y, c (R.markTarget (f.totalize (R.markSource.symm y))) =
        MeromorphicFunction.ratFuncEquiv F (c y) := by
  let R := h.toHolomorphicRealisation hFull
  let α := Classical.choose h
  let β := Classical.choose (Classical.choose_spec h)
  have hF := (Classical.choose_spec (Classical.choose_spec h)).2.2.2
  refine ⟨R, Diffeomorph.refl 𝓘(ℂ) (OnePoint ℂ) ω, fun y => ?_⟩
  change α (f.totalize (β.symm y)) = MeromorphicFunction.ratFuncEquiv F y
  have he := hF (β.symm y)
  change MeromorphicFunction.ratFuncEquiv F (β (β.symm y)) =
    α (f.totalize (β.symm y)) at he
  exact he.symm.trans (congrArg (fun z : OnePoint ℂ => MeromorphicFunction.ratFuncEquiv F z)
    (β.apply_symm_apply y))

/-- Marked rational realisability is equivalent to intrinsic realisability
on the whole genus-zero source. -/
theorem exists_marked_rational_realisation_iff
    (hg : HasGenus S 0) (hFull : (f.source : Set S) = univ)
    (hValues : ∃ x y, f.totalize x ≠ f.totalize y) :
    (∃ F : RatFunc ℂ, IsMarkedRationalRealisation f A F) ↔
      Nonempty (HolomorphicRealisation f A) :=
  ⟨fun ⟨_, h⟩ => ⟨h.toHolomorphicRealisation hFull⟩,
    fun ⟨R⟩ => R.exists_marked_rational_realisation hg hFull hValues⟩

end Thurston