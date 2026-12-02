module

public import TauCeti.Topology.Covering.PuncturedDisc
public import Thurston.MS.LocalInverse

@[expose] public section

/-! # Conformal power coordinates at the ends of a finite cover -/

open Set Filter Topology Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

/-- The punctured unit disc with its inherited complex atlas. -/
def unitDiscPuncturedOpen : TopologicalSpace.Opens ℂ :=
  ⟨ball (0 : ℂ) 1 \ {0}, isOpen_ball.sdiff isClosed_singleton⟩

/-- A connected cover of the punctured disc with positive finite degree and
a holomorphic projection is conformally the power map of that degree. -/
theorem exists_conformal_finite_puncturedDisc_power_model
    {E : Type*} [TopologicalSpace E] [PathConnectedSpace E] [LocallyPathConnectedSpace E]
    [ChartedSpace ℂ E] [IsManifold 𝓘(ℂ) ω E]
    {p : E → unitDiscPuncturedOpen} (hp : IsCoveringMap p)
    (hh : ∀ y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (Subtype.val ∘ p : E → ℂ) y)
    {d : ℕ} (hd : 0 < d) (w : unitDiscPuncturedOpen) (hw : Nat.card (p ⁻¹' {w}) = d) :
    ∃ e : E ≃ₜ unitDiscPuncturedOpen,
      (∀ y, (p y : ℂ) = (e y : ℂ) ^ d) ∧
      (∀ w, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e.symm w) ∧
      ∀ y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e y := by
  let p' : E → ↥(ball (0 : ℂ) 1 \ {0}) := p
  have hp' : IsCoveringMap p' := hp
  obtain ⟨e, he⟩ := (hp'.exists_homeomorph_puncturedDiscPow_comp_eq_iff hd.ne' w).2 hw
  let e' : E ≃ₜ unitDiscPuncturedOpen := e
  let G : E → ℂ := Subtype.val ∘ p
  have he' (y : E) : G y = (e' y : ℂ) ^ d := by
    calc
      G y = (p' y : ℂ) := rfl
      _ = (e y : ℂ) ^ d := by
        simpa only [Function.comp_apply, TauCeti.coe_puncturedDiscPow_apply] using
          (congrArg Subtype.val (congrFun he y)).symm
      _ = (e' y : ℂ) ^ d := rfl
  have hi (y : E) : ∃ N ∈ 𝓝 y, InjOn G N := by
    let h := hp.isLocalHomeomorph
    refine ⟨(h.localInverseAt y).target, (h.localInverseAt y).open_target.mem_nhds
      h.self_mem_localInverseAt_target, ?_⟩
    exact Subtype.val_injective.comp_injOn h.injOn_localInverseAt_target
  have hsymm (u : unitDiscPuncturedOpen) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e'.symm u := by
    let y := e'.symm u
    obtain ⟨i, his, hiL, -⟩ := MS.exists_holomorphic_localInverse (g := G) (u := y)
      (Eventually.of_forall hh) (hi y)
    let P : unitDiscPuncturedOpen → ℂ := fun z => (z : ℂ) ^ d
    have hP : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) P u := by
      have hpow : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z : ℂ => z ^ d) (u : ℂ) :=
        mdifferentiableAt_iff_differentiableAt.2 ((hasDerivAt_pow d (u : ℂ)).differentiableAt)
      exact hpow.comp u ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
    have hcomp (z : unitDiscPuncturedOpen) : G (e'.symm z) = P z := by
      rw [he', e'.apply_symm_apply]
    have hiP : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) i (P u) := by
      rw [← hcomp u]
      exact his.self_of_nhds
    have heq : i ∘ P =ᶠ[𝓝 u] e'.symm := by
      filter_upwards [e'.symm.continuous.continuousAt.eventually hiL] with z hz
      change i (P z) = e'.symm z
      rwa [← hcomp z]
    exact (hiP.comp u hP).congr_of_eventuallyEq heq.symm
  refine ⟨e', he', hsymm, fun y => ?_⟩
  have hi' : ∃ N ∈ 𝓝 (e' y), InjOn e'.symm N := ⟨univ, univ_mem, e'.symm.injective.injOn⟩
  obtain ⟨j, hj, -, hjR⟩ := MS.exists_holomorphic_localInverse (g := e'.symm)
    (Eventually.of_forall hsymm) hi'
  have hjy : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) j y := by
    simpa only [e'.symm_apply_apply] using hj.self_of_nhds
  have heq : e' =ᶠ[𝓝 y] j := by
    have h : ∀ᶠ z in 𝓝 y, e'.symm (j z) = z := by
      simpa only [e'.symm_apply_apply] using hjR
    filter_upwards [h] with z hz
    exact e'.symm.injective ((e'.symm_apply_apply z).trans hz.symm)
  exact hjy.congr_of_eventuallyEq heq

end Thurston
