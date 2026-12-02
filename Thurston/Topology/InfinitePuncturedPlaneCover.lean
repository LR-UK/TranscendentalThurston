module

public import Thurston.Topology.TwoPunctureCover
public import Thurston.Cylinder.CaseERay
public import Thurston.MS.LocalInverse
public import TauCeti.Analysis.Complex.Conformal.EntireInjection

@[expose] public section

/-! # Infinite regular coverings of the twice-punctured sphere -/

open Set Function Filter Topology
open scoped Manifold ContDiff
noncomputable section

namespace Thurston

/-- An open path-connected region of the plane that covers the
punctured plane holomorphically with infinite degree is the whole
plane. Its connected covering is the exponential covering, and the
resulting holomorphic embedding of the plane in itself is affine. -/
theorem eq_univ_of_infinite_covering_puncturedComplex
    {V : Set ℂ} (hV : IsOpen V) (hVc : IsPathConnected V)
    {p : ℂ → ℂ} (hpd : ∀ z ∈ V, DifferentiableAt ℂ p z)
    (hp0 : ∀ z ∈ V, p z ≠ 0)
    (hCov : IsCoveringMap (fun z : V => (⟨p z, hp0 z z.2⟩ : PuncturedComplex)))
    {x : PuncturedComplex}
    (hI : ((fun z : V => (⟨p z, hp0 z z.2⟩ : PuncturedComplex)) ⁻¹' {x}).Infinite) :
    V = univ := by
  let P (z : V) : PuncturedComplex := ⟨p z, hp0 z z.2⟩
  let Exp (z : ℂ) : PuncturedComplex := ⟨z.exp, z.exp_ne_zero⟩
  letI : PathConnectedSpace V := isPathConnected_iff_pathConnectedSpace.1 hVc
  letI : LocallyPathConnectedSpace V := hV.locallyPathConnectedSpace
  letI : PathConnectedSpace PuncturedComplex :=
    (show Surjective Exp from fun w => ⟨Complex.log w, Subtype.ext (Complex.exp_log w.2)⟩
      ).pathConnectedSpace Complex.isCoveringMap_exp.continuous
  letI := PuncturedComplex.isCyclic_fundamentalGroup
  let γ := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x PuncturedComplex.one)
  have hg : Injective (hCov.monodromy γ) := by
    apply Function.LeftInverse.injective (g := hCov.monodromy γ.symm)
    intro z
    rw [← hCov.monodromy_trans_apply, Path.Homotopic.Quotient.trans_symm, hCov.monodromy_refl]
    rfl
  letI : Infinite (P ⁻¹' {PuncturedComplex.one}) :=
    @Infinite.of_injective _ _ hI.to_subtype (hCov.monodromy γ) hg
  let e₀ : P ⁻¹' {PuncturedComplex.one} := hCov.monodromy γ ⟨hI.nonempty.choose, hI.nonempty.choose_spec⟩
  let f₀ : Exp ⁻¹' {PuncturedComplex.one} := ⟨0, Subtype.ext Complex.exp_zero⟩
  letI : Infinite (Exp ⁻¹' {PuncturedComplex.one}) := by
    let c : ℂ := 2 * Real.pi * Complex.I
    have hc : c ≠ 0 := by
      dsimp [c]
      exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) Complex.I_ne_zero
    let u (n : ℤ) : Exp ⁻¹' {PuncturedComplex.one} :=
      ⟨n * c, Subtype.ext (Complex.exp_eq_one_iff.2 ⟨n, rfl⟩)⟩
    exact Infinite.of_injective u fun n m h => by
      have he : (n : ℂ) * c = (m : ℂ) * c := congrArg (fun z : Exp ⁻¹' {PuncturedComplex.one} => (z : ℂ)) h
      exact_mod_cast (mul_right_cancel₀ hc he)
  obtain ⟨e, -, he⟩ := hCov.exists_homeomorph_comp_eq_of_card_fiber_eq Complex.isCoveringMap_exp
    e₀ f₀ (by simp)
  let F (z : ℂ) : ℂ := e.symm z
  have hFc : Continuous F := continuous_subtype_val.comp e.symm.continuous
  have hFe (z : ℂ) : p (F z) = z.exp := by
    have h := congrArg Subtype.val (congrFun he (e.symm z))
    simpa [F, Exp, P] using h.symm
  have hF : Differentiable ℂ F := by
    intro z
    obtain ⟨U, hU, hInj⟩ := (hCov.isLocalHomeomorph (e.symm z))
    have hN : ∃ W ∈ 𝓝 (F z), InjOn p W := by
      refine ⟨Subtype.val '' U.source,
        ((hV.isOpenEmbedding_subtypeVal).isOpenMap _ U.open_source).mem_nhds ⟨_, hU, rfl⟩, ?_⟩
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
      have hpab : P a = P b := Subtype.ext hab
      change (fun z : V => (⟨p z, hp0 z z.2⟩ : PuncturedComplex)) a =
        (fun z : V => (⟨p z, hp0 z z.2⟩ : PuncturedComplex)) b at hpab
      rw [hInj] at hpab
      exact congrArg Subtype.val (U.injOn ha hb hpab)
    have hNear : ∀ᶠ w in 𝓝 (F z), w ∈ V := hV.mem_nhds (e.symm z).2
    obtain ⟨g, hgDiff, hgp, -⟩ := MS.exists_holomorphic_localInverse (g := p)
      (hNear.mono fun w hw =>
        (hpd w hw).mdifferentiableAt) hN
    have hDiff : DifferentiableAt ℂ g z.exp := by
      rw [← hFe z]
      exact hgDiff.self_of_nhds.differentiableAt
    refine (hDiff.comp z (Complex.differentiable_exp z)).congr_of_eventuallyEq ?_
    filter_upwards [hFc.continuousAt.eventually hgp] with w hw
    simpa only [Function.comp_apply, hFe] using hw.symm
  have hFi : Injective F := fun _ _ h => e.symm.injective (Subtype.ext h)
  obtain ⟨a, b, ha, hab⟩ := hF.exists_eq_mul_add_of_injective hFi
  apply eq_univ_of_forall
  intro z
  have hz : F ((z - b) / a) = z := by
    rw [hab]
    field_simp
    ring
  exact hz ▸ (e.symm ((z - b) / a)).2

end Thurston

