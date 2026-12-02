module

public import Thurston.Levy.PuncturedCoverComponents
public import Thurston.Teichmuller.CentredTargetChart
public import Thurston.Cylinder.RayTeichBase

@[expose] public section

/-! # Finite conformal power charts above a marked target point -/

open Set Function Metric Topology TauCeti LiZhongQC
open scoped Manifold ContDiff
noncomputable section

namespace Thurston

universe u v

/-- Restrict a finite holomorphic cover of a punctured compact surface
to one punctured coordinate disc, then take its finitely many power charts. -/
theorem exists_finite_cover_power_charts_at_mark
    {E : Type u} {Y : Type v} [TopologicalSpace E] [ChartedSpace ℂ E]
    [IsManifold 𝓘(ℂ) ω E] [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ) ω Y] {A : Finset Y} (a : A)
    {p : E → puncturedOpens A} (hp : IsCoveringMap p) (hFin : ∀ y, (p ⁻¹' {y}).Finite)
    (hHol : ∀ x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (Subtype.val ∘ p : E → Y) x) :
    ∃ b : OpenPartialHomeomorph Y ℂ, (a : Y) ∈ b.source ∧ b a = 0 ∧
      b.target = ball (0 : ℂ) 1 ∧
      ∃ (I : Type u) (F : I → unitDiscPuncturedOpen → E) (d : I → ℕ),
        Finite I ∧ (∀ i, 0 < d i) ∧ (∀ i, IsOpenEmbedding (F i)) ∧
        (∀ i z, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (F i) z) ∧
        (∀ i (z : unitDiscPuncturedOpen), (p (F i z) : Y) = b.symm ((z : ℂ) ^ d i)) ∧
        (∀ x, (p x : Y) ∈ b.source → ∃ i z, F i z = x) := by
  have hA : IsClosed ((A : Set Y) \ {(a : Y)}) := (A.finite_toSet.sdiff (t := {(a : Y)})).isClosed
  obtain ⟨b, ha, hSub, hTar, hb₀, hB⟩ :=
    exists_centred_targetDiscChart hA.isOpen_compl (show (a : Y) ∉ (A : Set Y) \ {↑a} by simp)
  let V : Set (puncturedOpens A) := Subtype.val ⁻¹' b.source
  have hV : IsOpen V := b.open_source.preimage continuous_subtype_val
  have hTarDisc (z : unitDiscPuncturedOpen) : (z : ℂ) ∈ b.target := hTar.symm ▸ z.2.1
  have hAvoid (z : unitDiscPuncturedOpen) : b.symm z ∈ puncturedOpens A := by
    change b.symm z ∉ (A : Set Y)
    intro hz
    apply hSub (b.map_target (hTarDisc z))
    refine ⟨hz, ?_⟩
    change b.symm z ≠ a
    intro he
    exact z.2.2 (by rw [← b.right_inv (hTarDisc z), he, hb₀]; rfl)
  have hBMem (y : V) : b (y : puncturedOpens A) ∈ unitDiscPuncturedOpen := by
    have hy : ((y : puncturedOpens A) : Y) ∈ b.source := y.2
    refine ⟨hTar ▸ b.map_source hy, ?_⟩
    intro he
    have hy₀ : b ((y : puncturedOpens A) : Y) = b a := by rw [hb₀]; exact he
    have hEq := b.injOn hy ha hy₀
    have hn : ((y : puncturedOpens A) : Y) ∉ (A : Set Y) := (y : puncturedOpens A).2
    exact hn (hEq.symm ▸ a.2)
  let e : V ≃ₜ unitDiscPuncturedOpen :=
    { toFun := fun y => ⟨b (y : puncturedOpens A), hBMem y⟩
      invFun := fun z => ⟨⟨b.symm z, hAvoid z⟩, b.map_target (hTarDisc z)⟩
      left_inv := fun y => Subtype.ext (Subtype.ext (b.left_inv y.2))
      right_inv := fun z => Subtype.ext (b.right_inv (hTarDisc z))
      continuous_toFun := (b.continuousOn.comp_continuous
        (continuous_subtype_val.comp continuous_subtype_val) (fun y => y.2)).subtype_mk _
      continuous_invFun := ((b.symm.continuousOn.comp_continuous continuous_subtype_val
        hTarDisc).subtype_mk _).subtype_mk _ }
  let U : TopologicalSpace.Opens E := ⟨p ⁻¹' V, hV.preimage hp.continuous⟩
  let R (x : U) : V := ⟨p x, x.2⟩
  let q (x : U) : unitDiscPuncturedOpen := e (R x)
  have hQ : IsCoveringMap q := (hp.restrictPreimage V).homeomorph_comp e
  have hEqQ (x : U) : (q x : ℂ) = b (p x : Y) := rfl
  have hBackQ (x : U) : b.symm (q x : ℂ) = (p x : Y) := b.left_inv x.2
  have hFinQ (z : unitDiscPuncturedOpen) : (q ⁻¹' {z}).Finite := by
    let y : puncturedOpens A := e.symm z
    let : Finite (p ⁻¹' {y}) := (hFin y).to_subtype
    have hF (x : q ⁻¹' {z}) : p (x : U) = y := by
      have he : e (R (x : U)) = z := x.2
      exact congrArg Subtype.val ((e.symm_apply_apply _).symm.trans (congrArg e.symm he))
    apply Finite.of_injective (fun x : q ⁻¹' {z} =>
      (⟨(x : U), hF x⟩ : p ⁻¹' {y}))
    intro x x' he
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun (w : p ⁻¹' {y}) => (w : E)) he
  have hHolQ (x : U) :
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (Subtype.val ∘ q : U → ℂ) x := by
    have he : (Subtype.val ∘ q : U → ℂ) = b ∘ (Subtype.val ∘ p : E → Y) ∘ Subtype.val :=
      funext hEqQ
    rw [he]
    exact ((contMDiffAt_of_mem_maximalAtlas hB x.2).mdifferentiableAt (by decide)).comp x
      ((hHol x).comp x ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero))
  obtain ⟨hJ, hCharts⟩ :=
    exists_conformal_component_power_charts hQ hFinQ hHolQ puncturedDiscBasepoint
  choose F d hd hF hFD hPow hRange using hCharts
  let G (i : ConnectedComponents U) (z : unitDiscPuncturedOpen) : E := F i z
  refine ⟨b, ha, hb₀, hTar, ConnectedComponents U, G, d, hJ, hd, ?_, ?_, ?_, ?_⟩
  · exact fun i => U.isOpen.isOpenEmbedding_subtypeVal.comp (hF i)
  · exact fun i z => ((contMDiff_subtype_val (n := 1)).mdifferentiableAt
      one_ne_zero).comp z (hFD i z)
  · intro i z
    rw [← hBackQ (F i z), hPow i z]
    exact congrArg (fun w : ℂ => b.symm w) (coe_puncturedDiscPow_apply (hd i).ne' z)
  · intro x hx
    let z : U := ⟨x, hx⟩
    have hz : z ∈ range (F (ConnectedComponents.mk z)) := by
      rw [hRange]
      exact mem_preimage.2 (mem_singleton _)
    obtain ⟨w, hw⟩ := hz
    exact ⟨ConnectedComponents.mk z, w, congrArg Subtype.val hw⟩

end Thurston