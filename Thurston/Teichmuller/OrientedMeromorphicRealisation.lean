module

public import Thurston.Topology.OrientedSphereMarkings
public import Thurston.Teichmuller.SphereRealisationFromCoordinates

@[expose] public section

/-! # Oriented meromorphic realisation on the sphere -/

open Set Function Filter Topology SurfaceDynamics LiZhongQC
open scoped Manifold ContDiff
noncomputable section

namespace Thurston

local instance instChartedSpaceComplexOnePointOrientedMeromorphicRealisation :
    ChartedSpace ℂ (OnePoint ℂ) := OnePoint.instChartedSpace
local notation "Sphere" => OnePoint ℂ

variable {f g : LocalMap Sphere} {A B : Set Sphere} {e : Sphere}

/-- The marked sphere coordinates both have degree one. -/
def IsOrientedMarkedMeromorphicRealisation (f : LocalMap Sphere) (A : Set Sphere) (e : Sphere)
    (F : ℂ → Sphere) : Prop :=
  MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F ∧ ∃ α β : Sphere ≃ₜ Sphere,
    PositiveSphereHomeomorph α ∧ PositiveSphereHomeomorph β ∧
    IsotopicToIdRel A (β.trans α.symm) ∧ β e = OnePoint.infty ∧
    ∀ z : ℂ, F z = α (f.totalize (β.symm z))

/-- Positive isotopic coordinate changes preserve the actual same
meromorphic function in the marked class. -/
theorem IsOrientedMarkedMeromorphicRealisation.mapCoordinates
    {F : ℂ → Sphere} (hF : IsOrientedMarkedMeromorphicRealisation f A e F)
    (hsource : (f.source : Set Sphere) = {e}ᶜ)
    (α β : Sphere ≃ₜ Sphere) (hα : PositiveSphereHomeomorph α) (hβ : PositiveSphereHomeomorph β)
    (hB : B = β '' A) (hIso : IsotopicToIdRel A (α.trans β.symm))
    (hmap : ∀ x ∈ (f.source : Set Sphere), g.totalize (β x) = α (f.totalize x)) :
    IsOrientedMarkedMeromorphicRealisation g B (β e) F := by
  obtain ⟨hF, a, b, ha, hb, hIso₀, hbInf, he⟩ := hF
  have hIso' : IsotopicToIdRel B ((β.symm.trans b).trans (α.symm.trans a).symm) := by
    rw [hB]
    refine ((hIso₀.trans hIso).conj β).congr fun z => ?_
    change β (β.symm (α (a.symm (b (β.symm z))))) = α (a.symm (b (β.symm z)))
    rw [β.apply_symm_apply]
  refine ⟨hF, α.symm.trans a, β.symm.trans b, hα.symm.trans ha, hβ.symm.trans hb, hIso', ?_, fun z => ?_⟩
  · change b (β.symm (β e)) = OnePoint.infty
    rwa [β.symm_apply_apply]
  · let x := b.symm (z : Sphere)
    have hx : x ∈ (f.source : Set Sphere) := by
      rw [hsource, mem_compl_iff, mem_singleton_iff]
      intro h
      exact OnePoint.coe_ne_infty z ((b.apply_symm_apply _).symm.trans ((congrArg b h).trans hbInf))
    change F z = a (α.symm (g.totalize (β x)))
    rw [hmap x hx, α.symm_apply_apply]
    exact he z

/-- An oriented sphere-valued function has a concrete model and a
quasiconformal approximation of the chosen target marking. -/
theorem IsOrientedMarkedMeromorphicRealisation.exists_approximable_model
    {F : ℂ → Sphere} (hF : IsOrientedMarkedMeromorphicRealisation f A e F)
    (hsource : (f.source : Set Sphere) = {e}ᶜ)
    (hApprox : ∀ a : Sphere ≃ₜ Sphere, PositiveSphereHomeomorph a → ∃ u : Sphere ≃ₜ Sphere,
      IsQuasiconformal u ∧ IsotopicToIdRel A (u.trans a.symm)) :
    ∃ (R : TopologicalHolomorphicRealisation f A) (c : R.carrier ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Sphere),
      c (R.markSource e) = OnePoint.infty ∧ R.planeExpression c = F ∧
        ∃ u : Sphere ≃ₜ R.carrier, IsQuasiconformal u ∧ IsotopicToIdRel A (u.trans R.markTarget.symm) := by
  obtain ⟨hF, a, b, ha, -, hIso, hb, he⟩ := hF
  exact ⟨topologicalRealisationOfSphereCoordinates hsource a b hb hIso hF he,
    Diffeomorph.refl 𝓘(ℂ) Sphere ω, hb,
    planeExpression_topologicalRealisationOfSphereCoordinates hsource a b hb hIso hF he,
    hApprox a ha⟩

/-- Moving to the other positive coordinate system and back gives
equivalent marked meromorphic realisations. -/
theorem isOrientedMarkedMeromorphicRealisation_iff_of_coordinates
    {F : ℂ → Sphere}
    (hsource : (f.source : Set Sphere) = {e}ᶜ) (α β : Sphere ≃ₜ Sphere)
    (hα : PositiveSphereHomeomorph α) (hβ : PositiveSphereHomeomorph β)
    (hsource' : (g.source : Set Sphere) = {β e}ᶜ)
    (hB : B = β '' A) (hIso : IsotopicToIdRel A (α.trans β.symm))
    (hdom : ∀ x : Sphere, β x ∈ g.source ↔ x ∈ f.source)
    (hmap : ∀ x ∈ (f.source : Set Sphere), g.totalize (β x) = α (f.totalize x)) :
    IsOrientedMarkedMeromorphicRealisation f A e F ↔
      IsOrientedMarkedMeromorphicRealisation g B (β e) F := by
  have hback : A = β.symm '' B := by
    rw [hB, image_image]
    simp only [β.symm_apply_apply, image_id']
  have hIso' : IsotopicToIdRel B (α.symm.trans β) := by
    rw [hB]
    refine (hIso.symm.conj β).congr fun x => ?_
    change β (α.symm (β (β.symm x))) = β (α.symm x)
    rw [β.apply_symm_apply]
  have hmap' (x : Sphere) (hx : x ∈ (g.source : Set Sphere)) :
      f.totalize (β.symm x) = α.symm (g.totalize x) := by
    have he := hdom (β.symm x)
    rw [β.apply_symm_apply] at he
    have h := hmap (β.symm x) (he.1 hx)
    rw [β.apply_symm_apply] at h
    exact (α.symm_apply_eq.2 h).symm
  refine ⟨fun h => h.mapCoordinates hsource α β hα hβ hB hIso hmap, fun h => ?_⟩
  have h' := h.mapCoordinates hsource' α.symm β.symm hα.symm hβ.symm hback hIso' hmap'
  rwa [β.symm_apply_apply] at h'

/-- Uniformization of the complex sphere turns the QC model into an
oriented meromorphic realisation. -/
theorem HolomorphicRealisation.exists_oriented_meromorphic_realisation
    (R : HolomorphicRealisation f A) (hg : HasGenus Sphere 0)
    (hsource : (f.source : Set Sphere) = {e}ᶜ)
    (hPosQC : ∀ u : Sphere ≃ₜ Sphere, IsQuasiconformal u → PositiveSphereHomeomorph u) :
    ∃ F, IsOrientedMarkedMeromorphicRealisation f A e F := by
  have hs (x : Sphere) : x ∈ (f.source : Set Sphere) ↔ x ≠ e := by
    rw [hsource, mem_compl_iff, mem_singleton_iff]
  obtain ⟨c, hInf, hF⟩ := R.exists_planeExpression_of_genus_zero hg hs
  let a := R.markTarget.trans c.toHomeomorph
  let b := R.markSource.trans c.toHomeomorph
  have hC : IsQuasiconformal c.toHomeomorph := ⟨1, isKQuasiconformal_one_of_biholomorph c⟩
  have ha : PositiveSphereHomeomorph a := hPosQC a (R.markTarget_qc.trans hC)
  have hb : PositiveSphereHomeomorph b := hPosQC b (R.markSource_qc.trans hC)
  have hIso : IsotopicToIdRel A (b.trans a.symm) := R.isotopic.congr fun x => by
    change R.markTarget.symm (R.markSource x) = R.markTarget.symm (c.symm (c (R.markSource x)))
    rw [c.symm_apply_apply]
  exact ⟨R.planeExpression c, hF, a, b, ha, hb, hIso, hInf, fun _ => rfl⟩

end Thurston
