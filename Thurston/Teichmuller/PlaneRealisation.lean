module

public import Thurston.Teichmuller.Realisation
public import Thurston.Teichmuller.LZBridge
public import Thurston.Teichmuller.SphereCharts
public import LiZhongQC.Lemmas.LowGenusQC
public import TauCeti.Geometry.Manifold.Complex.Analytic
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Automorphism

@[expose] public section

/-! # The plane expression and affine conjugacy of one-puncture realisations -/

open Set Function Topology OnePoint SurfaceDynamics LiZhongQC
open scoped Manifold ContDiff

noncomputable section

namespace Thurston.HolomorphicRealisation

local instance : ChartedSpace ℂ (OnePoint ℂ) := OnePoint.instChartedSpace

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  {f : LocalMap S} {A : Set S}

/-- Write a marked realisation in a conformal sphere coordinate. The
same coordinate is used at both the source and the target. -/
def planeExpression (R : HolomorphicRealisation f A)
    (e : R.carrier ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) (z : ℂ) : OnePoint ℂ :=
  e (R.markTarget (f.totalize (R.markSource.symm (e.symm (z : OnePoint ℂ)))))

private theorem planeExpression_source (R : HolomorphicRealisation f A)
    (e : R.carrier ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) {a : S}
    (hsource : ∀ x : S, x ∈ (f.source : Set S) ↔ x ≠ a)
    (hinf : e (R.markSource a) = OnePoint.infty) (z : ℂ) :
    R.markSource.symm (e.symm (z : OnePoint ℂ)) ∈ (f.source : Set S) := by
  apply (hsource _).2
  intro h
  apply OnePoint.coe_ne_infty z
  rw [← hinf, ← h, R.markSource.apply_symm_apply, e.apply_symm_apply]

/-- If the unique excluded point is sent to infinity, the plane expression
is holomorphic as a sphere-valued map on the whole plane. -/
theorem mdifferentiable_planeExpression (R : HolomorphicRealisation f A)
    (e : R.carrier ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) {a : S}
    (hsource : ∀ x : S, x ∈ (f.source : Set S) ↔ x ≠ a) (hinf : e (R.markSource a) = OnePoint.infty) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (R.planeExpression e) := by
  intro z
  let u := e.symm (z : OnePoint ℂ)
  have hU : u ∈ R.markSource '' (f.source : Set S) :=
    ⟨R.markSource.symm u, planeExpression_source R e hsource hinf z, R.markSource.apply_symm_apply u⟩
  have hOpen := R.markSource.isOpenMap _ f.source.isOpen
  have hf₀ := (R.holomorphic u hU).mdifferentiableAt (hOpen.mem_nhds hU)
  have he := (e.symm.contMDiff.mdifferentiable (by simp) (z : OnePoint ℂ)).comp z
    (OnePoint.contMDiff_coe.mdifferentiable (by simp) z)
  have hmid : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
      ((R.markTarget ∘ f.totalize ∘ R.markSource.symm) ∘ (e.symm ∘ OnePoint.some)) z :=
    hf₀.comp z he
  exact (e.contMDiff.mdifferentiable (by simp) _).comp z hmid

/-- A genus-zero marked realisation has a sphere coordinate sending
its unique omitted source point to infinity. -/
theorem exists_planeExpression_of_genus_zero
    [T2Space S] [ConnectedSpace S] [CompactSpace S]
    (R : HolomorphicRealisation f A) (hg : HasGenus S 0) {a : S}
    (hsource : ∀ x : S, x ∈ (f.source : Set S) ↔ x ≠ a) :
    ∃ e : R.carrier ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ,
      e (R.markSource a) = OnePoint.infty ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (R.planeExpression e) := by
  letI : T2Space R.carrier := R.markTarget.t2Space
  letI : ConnectedSpace R.carrier := R.markTarget.surjective.connectedSpace R.markTarget.continuous
  letI : CompactSpace R.carrier := R.markTarget.compactSpace
  have hgen : HasGenus R.carrier 0 :=
    hasGenus_of_homeomorph hg (X := LZBridge.closedRS R.carrier) R.markTarget
  obtain ⟨H, hH⟩ := s24q_sphere_model hgen
  rw [Thurston.chartedSpaceSphere_eq_onePoint] at hH
  let e : R.carrier ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ :=
    { toEquiv := H.toEquiv
      contMDiff_toFun := hH.1.contMDiff
      contMDiff_invFun := hH.homeomorph_symm.1.contMDiff }
  let p := e (R.markSource a)
  have h0 : ((0 : ℂ) : OnePoint ℂ) ≠ (1 : ℂ) := OnePoint.coe_injective.ne zero_ne_one
  have hp : ∃ x y : OnePoint ℂ, x ≠ y ∧ x ≠ p ∧ y ≠ p := by
    by_cases hpInf : p = OnePoint.infty
    · exact ⟨(0 : ℂ), (1 : ℂ), h0, hpInf ▸ OnePoint.coe_ne_infty 0, hpInf ▸ OnePoint.coe_ne_infty 1⟩
    · by_cases hp₀ : p = (0 : ℂ)
      · exact ⟨OnePoint.infty, (1 : ℂ), (OnePoint.coe_ne_infty 1).symm, (fun h => hpInf h.symm), hp₀ ▸ h0.symm⟩
      · exact ⟨OnePoint.infty, (0 : ℂ), (OnePoint.coe_ne_infty 0).symm, (fun h => hpInf h.symm), (fun h => hp₀ h.symm)⟩
  obtain ⟨x, y, hxy, hxp, hyp⟩ := hp
  have hxa : e.symm x ≠ R.markSource a := by
    intro h
    apply hxp
    exact (e.apply_symm_apply x).symm.trans (congrArg (fun u => e u) h)
  have hya : e.symm y ≠ R.markSource a := by
    intro h
    apply hyp
    exact (e.apply_symm_apply y).symm.trans (congrArg (fun u => e u) h)
  obtain ⟨E, ⟨-, -, hE⟩, -⟩ :=
    e.existsUnique_apply_eq_zero_one_infty (by simp) (e.symm.injective.ne hxy) hxa hya
  exact ⟨E, hE, mdifferentiable_planeExpression R E hsource hE⟩

/-- A sphere-valued holomorphic function on the plane that omits
infinity has an entire complex-valued expression. -/
theorem exists_entire_planeExpression
    (R : HolomorphicRealisation f A)
    (e : R.carrier ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) {a : S}
    (hsource : ∀ x : S, x ∈ (f.source : Set S) ↔ x ≠ a)
    (hinf : e (R.markSource a) = OnePoint.infty)
    (hmiss : ∀ z : ℂ, R.planeExpression e z ≠ OnePoint.infty) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z : ℂ, R.planeExpression e z = (g z : OnePoint ℂ) := by
  let F := R.planeExpression e
  let g := OnePoint.affineChart ∘ F
  have hge (z : ℂ) : F z = (g z : OnePoint ℂ) := by
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.mp (hmiss z)
    have he : (w : OnePoint ℂ) = F z := hw
    simp [g, ← he]
  have hdF := mdifferentiable_planeExpression R e hsource hinf
  refine ⟨g, fun z => ?_, hge⟩
  have hdiff : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z : ℂ => (g z : OnePoint ℂ)) z :=
    (hdF z).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => (hge w).symm)
  exact mdifferentiableAt_iff_differentiableAt.1 (OnePoint.mdifferentiableAt_coe_comp_iff.1 hdiff)

/-- A whole-domain biholomorphic conjugacy between two one-puncture
realisations is affine in coordinates sending the excluded points to
infinity. The equality of sphere-valued functions includes the poles. -/
theorem exists_affine_conjugacy_of_planeExpressions
    (R₁ R₂ : HolomorphicRealisation f A)
    (e₁ : R₁.carrier ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ)
    (e₂ : R₂.carrier ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) {a : S}
    (hsource : ∀ x : S, x ∈ (f.source : Set S) ↔ x ≠ a)
    (h₁inf : e₁ (R₁.markSource a) = OnePoint.infty) (h₂inf : e₂ (R₂.markSource a) = OnePoint.infty)
    (c : R₁.carrier ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ R₂.carrier)
    (hDom : ∀ u, R₂.markSource.symm (c u) ∈ (f.source : Set S) ↔
      R₁.markSource.symm u ∈ (f.source : Set S))
    (hConj : ∀ u, R₁.markSource.symm u ∈ (f.source : Set S) →
      R₂.markTarget (f.totalize (R₂.markSource.symm (c u))) =
        c (R₁.markTarget (f.totalize (R₁.markSource.symm u)))) :
    ∃ (C : OnePoint ℂ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) (α β : ℂ),
      α ≠ 0 ∧ C OnePoint.infty = OnePoint.infty ∧ (∀ z : ℂ, C z = ((α * z + β : ℂ) : OnePoint ℂ)) ∧
      ∀ z : ℂ, R₂.planeExpression e₂ (α * z + β) = C (R₁.planeExpression e₁ z) := by
  let C := (e₁.symm.trans c).trans e₂
  have ha : c (R₁.markSource a) = R₂.markSource a := by
    apply R₂.markSource.symm.injective
    rw [R₂.markSource.symm_apply_apply]
    by_contra hn
    have hmem := (hDom (R₁.markSource a)).1 ((hsource _).2 hn)
    rw [R₁.markSource.symm_apply_apply] at hmem
    exact (hsource a).1 hmem rfl
  have hCinf : C OnePoint.infty = OnePoint.infty := by
    change e₂ (c (e₁.symm OnePoint.infty)) = OnePoint.infty
    rw [← h₁inf, e₁.symm_apply_apply, ha]
    exact h₂inf.trans h₁inf.symm
  obtain ⟨α, β, hα, hC⟩ := Diffeomorph.exists_apply_coe_eq_mul_add (n := ω) C (by simp) hCinf
  refine ⟨C, α, β, hα, hCinf, hC, fun z => ?_⟩
  have hu : e₂.symm ((α * z + β : ℂ) : OnePoint ℂ) = c (e₁.symm (z : OnePoint ℂ)) := by
    apply e₂.injective
    change e₂ (e₂.symm ((α * z + β : ℂ) : OnePoint ℂ)) = e₂ (c (e₁.symm (z : OnePoint ℂ)))
    rw [e₂.apply_symm_apply]
    exact (hC z).symm
  change e₂ (R₂.markTarget (f.totalize (R₂.markSource.symm (e₂.symm
    ((α * z + β : ℂ) : OnePoint ℂ))))) = C (R₁.planeExpression e₁ z)
  rw [hu, hConj _ (planeExpression_source R₁ e₁ hsource h₁inf z)]
  simp [C, planeExpression]

end Thurston.HolomorphicRealisation
