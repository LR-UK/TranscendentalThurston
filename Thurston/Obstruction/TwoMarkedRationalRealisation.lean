module

public import Thurston.Obstruction.MarkedRationalRealisation
public import Thurston.Obstruction.TwoMarkedHolomorphicPower
public import Thurston.Obstruction.ConnectedThurstonCriterion
public import Thurston.Topology.ThreeMarkedCurves
public import Thurston.Teichmuller.SphereTwoMarkQCIsotopy

@[expose] public section

/-! # Realisation on a sphere with exactly two marks -/

open Set Function SurfaceDynamics LiZhongQC TauCeti TauCeti.RiemannSurface
open scoped Manifold ContDiff Matrix
noncomputable section
namespace Thurston

local instance twoMarkedRationalRealisationSphereChartedSpace : ChartedSpace ℂ (OnePoint ℂ) :=
  OnePoint.instChartedSpace

local notation "Sphere" => OnePoint ℂ

variable {S : Type} [TopologicalSpace S] [T2Space S] [ConnectedSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S} {f : LocalMap S}

omit [T2Space S] [ConnectedSpace S] in
/-- Two independent holomorphic sphere coordinates can be made to
agree at both marks by Möbius changes of coordinate. Relative isotopy
then gives an actual marked rational realisation. -/
theorem exists_marked_rational_realisation_of_two_marks
    (hA : A.card = 2)
    (α β : S ≃ₜ Sphere) (hα : IsQuasiconformal α) (hβ : IsQuasiconformal β)
    (g : FiniteHolomorphicMap Sphere Sphere) (hModel : ∀ x, g (β x) = α (f.totalize x)) :
    ∃ F : RatFunc ℂ, IsMarkedRationalRealisation f (A : Set S) F := by
  classical
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hA
  let zero : Sphere := (0 : ℂ)
  let infty : Sphere := OnePoint.infty
  have hNormal (u : S ≃ₜ Sphere) :
      ∃ c : Sphere ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Sphere, c (u a) = zero ∧ c (u b) = infty := by
    obtain ⟨M, -, hM₀, hMInf⟩ := OnePoint.exists_smul_zero_infty_eq (u.injective.ne hab)
    let C : Sphere ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Sphere :=
      { toEquiv := MulAction.toPerm M
        contMDiff_toFun := contMDiff_const_smul M
        contMDiff_invFun := contMDiff_const_smul M⁻¹ }
    refine ⟨C.symm, ?_, ?_⟩
    · exact C.symm_apply_eq.2 hM₀.symm
    · exact C.symm_apply_eq.2 hMInf.symm
  obtain ⟨c, hca, hcb⟩ := hNormal α
  obtain ⟨d, hda, hdb⟩ := hNormal β
  let l := α.trans c.toHomeomorph
  let r := β.trans d.toHomeomorph
  let K := l.symm.trans r
  have hl : IsQuasiconformal l := hα.trans ⟨1, isKQuasiconformal_one_of_biholomorph c⟩
  have hr : IsQuasiconformal r := hβ.trans ⟨1, isKQuasiconformal_one_of_biholomorph d⟩
  have hK₀ : K zero = zero := by
    change r (l.symm zero) = zero
    rw [← show l a = zero from hca, l.symm_apply_apply]
    exact hda.trans hca.symm
  have hKInf : K infty = infty := by
    change r (l.symm infty) = infty
    rw [← show l b = infty from hcb, l.symm_apply_apply]
    exact hdb.trans hcb.symm
  have hK := isIsotopicToIdRel_of_qc_fixes_sphere_ends K (hl.symm.trans hr) hK₀ hKInf
  have hMarked : l.symm '' sphereEnds = ({a,b} : Finset S) := by
    change l.symm '' {zero, infty} = ({a,b} : Finset S)
    rw [Set.image_insert_eq, Set.image_singleton, ← show l a = zero from hca,
      ← show l b = infty from hcb, l.symm_apply_apply, l.symm_apply_apply,
      Finset.coe_insert, Finset.coe_singleton]
  have hRel : IsotopicToIdRel (↑({a,b} : Finset S)) (r.trans l.symm) := by
    rw [← hMarked]
    refine (hK.conj l.symm).congr fun z => ?_
    change l.symm (r (l.symm (l z))) = l.symm (r z)
    rw [l.symm_apply_apply]
  let G := c ∘ g ∘ d.symm
  have hG : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G :=
    (c.contMDiff.mdifferentiable (by simp)).comp
      (g.holomorphic.comp (d.symm.contMDiff.mdifferentiable (by simp)))
  have hG₀ : G ≠ fun _ => infty := by
    obtain ⟨x, y, hxy⟩ := g.nonconstant
    intro he
    have he' : G (d x) = G (d y) := by simp [he]
    change c (g (d.symm (d x))) = c (g (d.symm (d y))) at he'
    rw [d.symm_apply_apply, d.symm_apply_apply] at he'
    exact hxy (c.injective he')
  let Q : MeromorphicFunction Sphere := ⟨G, hG, hG₀⟩
  refine ⟨MeromorphicFunction.ratFuncEquiv.symm Q, l, r, hl, hr, hRel, fun x => ?_⟩
  rw [MeromorphicFunction.ratFuncEquiv.apply_symm_apply Q]
  change c (g (d.symm (d (β x)))) = c (α (f.totalize x))
  rw [d.symm_apply_apply, hModel]

/-- In the twice-marked sphere case there are no essential
nonperipheral curve classes, so no Thurston obstruction. -/
theorem no_thurstonObstruction_of_two_marks
    (hg : HasGenus S 0) (hA : A.card = 2)
    (hForward : ∀ x : f.source, (x : S) ∈ (A : Set S) → f.map x ∈ A) :
    ¬ HasThurstonObstruction hForward := by
  rintro ⟨ι, F, d, c, -, -, hρ⟩
  let _ : Fintype ι := F
  let _ : DecidableEq ι := d
  let _ : IsEmpty (CurveRep A) :=
    isEmpty_curveRep_of_genus_zero_at_most_three_marks hg (by omega) (by omega)
  have hz : ((thurstonMatrix hForward c).map (↑) : Matrix ι ι ℂ) = 0 := by
    ext i j
    exact isEmptyElim (c i)
  rw [hz, spectrum.spectralRadius_zero] at hρ
  exact (not_le_of_gt zero_lt_one) hρ

end Thurston