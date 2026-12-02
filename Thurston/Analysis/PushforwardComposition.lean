module

public import Thurston.Analysis.PushforwardCompositionLocal
public import Thurston.Analysis.PushforwardFibreSummable

@[expose] public section

/-! # The actual holomorphic pushforward commutes with composition -/

open Set Function Filter Topology LiZhongQC
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

variable {Y Z X : Type*} [TopologicalSpace Y] [SecondCountableTopology Y]
  [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
  [TopologicalSpace Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]
  [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

/-- Summing actual inverse germs over the composite fibre equals doing the
two holomorphic pushforwards in succession. The summation order is justified
by absolute convergence on every composite fibre. -/
theorem pushforwardQD_comp_of_covering {q : Y → ℂ → ℂ} (hq : IsHolQuadDiff q)
    (hfin : quadDiffNorm q ≠ ⊤) {G : Y → Z} {H : Z → X} {V₁ : Set Y} {V₂ : Set Z}
    (hV₁ : IsOpen V₁) (hV₂ : IsOpen V₂)
    (hG : ∀ v ∈ V₁, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G v)
    (hH : ∀ v ∈ V₂, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) H v)
    (hcov : IsCoveringMap (fun v : ↥(V₁ ∩ G ⁻¹' V₂) => H (G v))) :
    pushforwardQD q (H ∘ G) (V₁ ∩ G ⁻¹' V₂) =
      pushforwardQD (pushforwardQD q G V₁) H V₂ := by
  classical
  let V := V₁ ∩ G ⁻¹' V₂
  have hV : IsOpen V := (show ContinuousOn G V₁ from fun v hv =>
    (hG v hv).continuousAt.continuousWithinAt).isOpen_inter_preimage hV₁ hV₂
  have hHG v (hv : v ∈ V) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (H ∘ G) v :=
    (hH (G v) hv.2).comp v (hG v hv.1)
  funext a z
  by_cases hz : z ∈ (chartAt ℂ a).target
  · let x := (chartAt ℂ a).symm z
    let I := (fun v : V₂ => H v) ⁻¹' {x}
    let J (v : I) := (fun w : V₁ => G w) ⁻¹' {(v.1 : Z)}
    let K := (fun w : V => H (G w)) ⁻¹' {x}
    let E : (Σ v : I, J v) ≃ K :=
      { toFun := fun u => by
          have he : G (u.2.1 : Y) = (u.1.1 : Z) := u.2.2
          have hpre : (u.2.1 : Y) ∈ G ⁻¹' V₂ := by
            change G (u.2.1 : Y) ∈ V₂
            rw [he]
            exact u.1.1.2
          exact ⟨⟨(u.2.1 : Y), u.2.1.2, hpre⟩, (congrArg H he).trans u.1.2⟩
        invFun := fun w => ⟨⟨⟨G (w.1 : Y), w.1.2.2⟩, w.2⟩, ⟨⟨(w.1 : Y), w.1.2.1⟩, rfl⟩⟩
        left_inv := by
          rintro ⟨⟨⟨v, hv⟩, hvx⟩, ⟨⟨w, hw⟩, he⟩⟩
          change G w = v at he
          subst v
          rfl
        right_inv := by
          rintro ⟨⟨w, hw⟩, hx⟩
          rfl }
    let A (w : K) := pushforwardQDTerm q (H ∘ G) a w.1
    have hs : Summable A :=
      (summable_norm_pushforwardQDTerm hq hfin hV hcov hHG a hz).of_norm
    have hs' : Summable (fun w => A (E w)) := hs.comp_injective E.injective
    rw [pushforwardQD, indicator_of_mem hz, pushforwardQD, indicator_of_mem hz]
    change (∑' w : K, A w) = ∑' v : I, pushforwardQDTerm (pushforwardQD q G V₁) H a v.1
    rw [← E.tsum_eq A, hs'.tsum_sigma' (fun v => hs'.comp_injective (i := Sigma.mk v) sigma_mk_injective)]
    refine tsum_congr fun (v : I) => ?_
    let y : Z := v.1
    let w := chartAt ℂ y y
    let D := deriv (MS.pairExpr H y a) w ^ 2
    have hsrc : H y ∈ (chartAt ℂ a).source := by
      rw [show H y = x from v.2]
      exact (chartAt ℂ a).map_target hz
    have hy : y ∈ (chartAt ℂ y).source := mem_chart_source ℂ y
    have hw : w ∈ (chartAt ℂ y).target := (chartAt ℂ y).map_source hy
    have hpre : (chartAt ℂ y).symm w = y := (chartAt ℂ y).left_inv hy
    change (∑' t : J v, A (E ⟨v, t⟩)) = (pushforwardQD q G V₁ y w) / D
    rw [pushforwardQD, indicator_of_mem hw, hpre, div_eq_mul_inv, ← tsum_mul_right]
    change (∑' t : J v, A (E ⟨v, t⟩)) = ∑' t : J v, pushforwardQDTerm q G y t.1 * D⁻¹
    refine tsum_congr fun t => ?_
    have ht : G (t.1 : Y) = y := t.2
    have hterm := pushforwardQDTerm_comp (q := q) a (hG _ t.1.2)
      (ht.symm ▸ hH y v.1.2) ((congrArg H ht).symm ▸ hsrc)
    change pushforwardQDTerm q (H ∘ G) a t.1 = _
    rw [hterm, ht, div_eq_mul_inv]
  · rw [pushforwardQD, indicator_of_notMem hz, pushforwardQD, indicator_of_notMem hz]

end Thurston
