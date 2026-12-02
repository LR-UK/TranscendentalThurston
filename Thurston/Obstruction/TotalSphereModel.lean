module

public import Thurston.Obstruction.RationalStrictIterate
public import Thurston.Teichmuller.SphereCharts
public import LiZhongQC.Lemmas.LowGenusQC

@[expose] public section

/-! # A holomorphic sphere representative for a total marked pullback -/

open Set Function SurfaceDynamics LiZhongQC TauCeti.RiemannSurface
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

universe u

local instance totalSphereModelChartedSpace : ChartedSpace ℂ (OnePoint ℂ) := OnePoint.instChartedSpace

/-- A compact genus-zero Riemann surface has a biholomorphic sphere coordinate. -/
theorem exists_biholomorphic_sphere_of_hasGenus_zero
    {X : Type u} [TopologicalSpace X] [T2Space X] [ConnectedSpace X] [CompactSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    (hg : HasGenus X 0) : Nonempty (X ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) := by
  obtain ⟨H, hH⟩ := s24q_sphere_model hg
  rw [chartedSpaceSphere_eq_onePoint] at hH
  let e : X ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ :=
    { toEquiv := H.toEquiv
      contMDiff_toFun := hH.1.contMDiff
      contMDiff_invFun := hH.homeomorph_symm.1.contMDiff }
  exact ⟨e⟩

variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S} {f : LocalMap S}

/-- Pull back the base complex structure, then uniformise each marked
sphere. A noninjective total map gives a holomorphic representative
of degree at least two in these independent coordinates. -/
theorem exists_sphere_model_of_total_marked_pullback
    (hg : HasGenus S 0) (h : PullbackHyp (A : Set S) f)
    (hfull : (f.source : Set S) = univ)
    (hvalues : ∃ x y, f.totalize x ≠ f.totalize y) (hni : ¬ Injective f.totalize) :
    ∃ (α β : S ≃ₜ OnePoint ℂ) (g : FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ)),
      (∀ x, g (β x) = α (f.totalize x)) ∧ 2 ≤ degree g := by
  let m : MarkedStructure S :=
    { carrier := S, marking := Homeomorph.refl S, isQuasiconformal := ⟨1, isKQuasiconformal_refl⟩ }
  let n := h.pb m
  have hn : HasGenus n.carrier 0 :=
    hasGenus_of_homeomorph hg (X := LZBridge.closedRS n.carrier) n.marking
  obtain ⟨C⟩ := exists_biholomorphic_sphere_of_hasGenus_zero hg
  obtain ⟨D⟩ := exists_biholomorphic_sphere_of_hasGenus_zero hn
  let H : n.carrier → S := f.totalize ∘ n.marking.symm
  have hH : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) H := by
    have he : n.marking '' (f.source : Set S) = univ := by
      rw [hfull, Set.image_univ_of_surjective n.marking.surjective]
    have hpb := (h.isMarkedPullback_pb m).1
    change MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) H (n.marking '' (f.source : Set S)) at hpb
    rwa [he, mdifferentiableOn_univ] at hpb
  let F := C ∘ H ∘ D.symm
  have hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F :=
    (C.contMDiff.mdifferentiable (by simp)).comp (hH.comp (D.symm.contMDiff.mdifferentiable (by simp)))
  let α := C.toHomeomorph
  let β := n.marking.trans D.toHomeomorph
  have hEq (x : S) : F (β x) = α (f.totalize x) := by
    change C (f.totalize (n.marking.symm (D.symm (D (n.marking x))))) = C (f.totalize x)
    rw [D.symm_apply_apply, n.marking.symm_apply_apply]
  obtain ⟨x, y, hxy⟩ := hvalues
  have hFn : ∃ u v, F u ≠ F v := ⟨β x, β y, by rw [hEq, hEq]; exact α.injective.ne hxy⟩
  let G := FiniteHolomorphicMap.ofMDifferentiable hF hFn
  have heG (x : S) : G (β x) = α (f.totalize x) := by
    change (FiniteHolomorphicMap.ofMDifferentiable hF hFn) (β x) = _
    rw [FiniteHolomorphicMap.coe_ofMDifferentiable]
    exact hEq x
  refine ⟨α, β, G, heG, ?_⟩
  by_contra! hLess
  have hdeg : degree G = 1 := by have := degree_pos G; omega
  let E := biholomorphOfDegreeEqOne G hdeg
  apply hni
  intro x y he
  apply β.injective
  apply E.injective
  change biholomorphOfDegreeEqOne G hdeg (β x) = biholomorphOfDegreeEqOne G hdeg (β y)
  simp only [biholomorphOfDegreeEqOne_toFun, heG, he]

/-- In the total quasiregular sphere setting, the two independent
holomorphic coordinates for the strict iterate follow from marked pullback. -/
theorem TeichM.exists_strictlyDecreasing_pullback_iterate_of_total_sphere
    (hg : HasGenus S 0) (hex : ¬ IsExceptionalType 0 A.card 0)
    (h : PullbackHyp (A : Set S) f) (hfull : (f.source : Set S) = univ)
    (hvalues : ∃ x y, f.totalize x ≠ f.totalize y) (hni : ¬ Injective f.totalize)
    (e : S → ℕ) (hlocal : ∀ x, TauCeti.IsLocalPowerAt f.totalize x (e x))
    (hbranch : ∀ x, 1 < e x → f.totalize x ∈ A)
    (horb : ¬ HasOrbifoldSignature2222 f.totalize e) :
    ∃ m : ℕ, 0 < m ∧ StrictlyDecreasesDist ((pullbackM hg hex h)^[m]) := by
  obtain ⟨α, β, G, hEq, hd⟩ := exists_sphere_model_of_total_marked_pullback hg h hfull hvalues hni
  exact exists_strictlyDecreasing_pullback_iterate_of_sphere_model hg hex h hfull e hlocal
    α β G hEq hd hbranch horb

end Thurston
