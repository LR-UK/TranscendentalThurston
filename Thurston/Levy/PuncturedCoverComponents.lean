module

public import Thurston.Levy.FinitePuncturedCover
public import TauCeti.Topology.Covering.Clopen
public import TauCeti.Topology.IsLocalHomeomorph
public import TauCeti.Analysis.Normed.Module.Connected

@[expose] public section

/-! # The finitely many conformal ends over a punctured disc -/

open Set Function Metric Topology TauCeti
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

/-- A finite covering of a connected base has finitely many components
when the base is locally path connected. The fibre over any one point
meets every component. -/
theorem finite_connectedComponents_of_finite_cover
    {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [PreconnectedSpace X] [LocallyPathConnectedSpace X]
    {p : E → X} (hp : IsCoveringMap p) (hfin : ∀ x, (p ⁻¹' {x}).Finite) (w : X) :
    Finite (ConnectedComponents E) := by
  haveI : LocallyPathConnectedSpace E := hp.isLocalHomeomorph.locallyPathConnectedSpace
  letI : Finite (p ⁻¹' {w}) := (hfin w).to_subtype
  apply Finite.of_surjective (fun z : p ⁻¹' {w} => ConnectedComponents.mk (z : E))
  intro C
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe C
  letI : Nonempty (connectedComponent x) := ⟨⟨x, mem_connectedComponent⟩⟩
  have hpC : IsCoveringMap ((connectedComponent x).domRestrict p) :=
    hp.domRestrict_of_isClopen hfin isClopen_connectedComponent
  obtain ⟨z, hz⟩ := hpC.surjective w
  exact ⟨⟨z, hz⟩, ConnectedComponents.coe_eq_coe'.2 z.2⟩

/-- Every component of a finite holomorphic cover of a punctured disc is
the image of a conformally embedded punctured disc and projects by an
integral power. These charts cover the entire source. -/
theorem exists_conformal_component_power_charts
    {E : Type*} [TopologicalSpace E] [ChartedSpace ℂ E] [IsManifold 𝓘(ℂ) ω E]
    {p : E → unitDiscPuncturedOpen} (hp : IsCoveringMap p)
    (hfin : ∀ w, (p ⁻¹' {w}).Finite)
    (hhol : ∀ x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (Subtype.val ∘ p : E → ℂ) x)
    (w : unitDiscPuncturedOpen) :
    Finite (ConnectedComponents E) ∧
      ∃ (φ : ConnectedComponents E → unitDiscPuncturedOpen → E)
        (d : ConnectedComponents E → ℕ) (hd : ∀ j, 0 < d j),
        (∀ j, IsOpenEmbedding (φ j)) ∧
        (∀ j z, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (φ j) z) ∧
        (∀ j z, p (φ j z) = puncturedDiscPow (hd j).ne' z) ∧
        ∀ j, range (φ j) = ConnectedComponents.mk ⁻¹' {j} := by
  haveI : PathConnectedSpace unitDiscPuncturedOpen :=
    isPathConnected_iff_pathConnectedSpace.1
      (isPathConnected_ball_sdiff_singleton (by simp [Complex.rank_real_complex]) (0 : ℂ) one_pos)
  haveI : LocallyPathConnectedSpace unitDiscPuncturedOpen :=
    unitDiscPuncturedOpen.isOpen.locallyPathConnectedSpace
  haveI : LocallyPathConnectedSpace E := hp.isLocalHomeomorph.locallyPathConnectedSpace
  refine ⟨finite_connectedComponents_of_finite_cover hp hfin w, ?_⟩
  have pointwise (j : ConnectedComponents E) :
      ∃ (φ : unitDiscPuncturedOpen → E) (d : ℕ) (hd : 0 < d),
        IsOpenEmbedding φ ∧ (∀ z, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ z) ∧
        (∀ z, p (φ z) = puncturedDiscPow hd.ne' z) ∧ range φ = ConnectedComponents.mk ⁻¹' {j} := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe j
    let V : TopologicalSpace.Opens E := ⟨connectedComponent x, isOpen_connectedComponent⟩
    let pV : V → unitDiscPuncturedOpen := fun z => p z
    have hpV : IsCoveringMap pV := hp.domRestrict_of_isClopen hfin isClopen_connectedComponent
    letI : ConnectedSpace V := Subtype.connectedSpace isConnected_connectedComponent
    letI : LocallyPathConnectedSpace V := V.isOpen.locallyPathConnectedSpace
    letI : PathConnectedSpace V := pathConnectedSpace_iff_connectedSpace.2 inferInstance
    have hholV (z : V) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (Subtype.val ∘ pV : V → ℂ) z :=
      (hhol (z : E)).comp z ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
    letI : Finite (p ⁻¹' {w}) := (hfin w).to_subtype
    have hfibre : (pV ⁻¹' {w}).Finite := by
      apply Finite.of_injective (fun z : pV ⁻¹' {w} => (⟨(z : V), z.2⟩ : p ⁻¹' {w}))
      intro z z' h
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun v : p ⁻¹' {w} => (v : E)) h
    haveI : Finite (pV ⁻¹' {w}) := hfibre.to_subtype
    obtain ⟨v, hv⟩ := hpV.surjective w
    haveI : Nonempty (pV ⁻¹' {w}) := ⟨⟨v, hv⟩⟩
    obtain ⟨e, he, heInv, -⟩ := exists_conformal_finite_puncturedDisc_power_model hpV hholV
      (Nat.card_pos (α := pV ⁻¹' {w})) w rfl
    refine ⟨Subtype.val ∘ e.symm, Nat.card (pV ⁻¹' {w}), Nat.card_pos, ?_, ?_, ?_, ?_⟩
    · exact V.isOpen.isOpenEmbedding_subtypeVal.comp e.symm.isOpenEmbedding
    · intro z
      exact ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero).comp z (heInv z)
    · intro z
      apply Subtype.ext
      change (pV (e.symm z) : ℂ) = (puncturedDiscPow _ z : ℂ)
      have hbase : (pV (e.symm z) : ℂ) = (z : ℂ) ^ Nat.card (pV ⁻¹' {w}) := by
        simpa only [e.apply_symm_apply] using he (e.symm z)
      exact hbase.trans (coe_puncturedDiscPow_apply (Nat.card_pos.ne')
        (show ↥(ball (0 : ℂ) 1 \ {0}) from z)).symm
    · rw [range_comp, e.symm.surjective.range_eq, image_univ, Subtype.range_val]
      ext y
      exact ConnectedComponents.coe_eq_coe'.symm
  choose φ d hd hopen hdiff hpow hrange using pointwise
  exact ⟨φ, d, hd, hopen, hdiff, hpow, hrange⟩

end Thurston
