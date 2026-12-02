module

public import Thurston.Levy.FillInverseDisc
public import TauCeti.Topology.Covering.Clopen
public import TauCeti.Topology.IsLocalHomeomorph

@[expose] public section

/-! # The degree-one inverse of a cap at an unramified preimage -/

open Set Function Metric Topology TauCeti
noncomputable section
namespace Thurston

/-- An unramified point over the centre of a disc with no other branch
values determines an embedded inverse disc. It includes the whole
punctured component containing the local inverse sheet. -/
theorem exists_inverse_disc_of_unramified_centre
    {X : Type*} [TopologicalSpace X] {f : X → ℂ} (hf : Continuous f)
    {R : ℝ} (hR : 0 < R)
    (hCov : IsCoveringMapOn f (ball (0 : ℂ) R \ {0}))
    (hFin : ∀ z ∈ ball (0 : ℂ) R \ {0}, (f ⁻¹' {z}).Finite)
    {x : X} (hx : f x = 0) (E : OpenPartialHomeomorph X ℂ)
    (hxE : x ∈ E.source) (hE : EqOn f E E.source) :
    ∃ g : C(↥(ball (0 : ℂ) R), X), (∀ z, f (g z) = (z : ℂ)) ∧
      IsEmbedding g ∧ g ⟨0, mem_ball_self hR⟩ = x := by
  let U := ball (0 : ℂ) R
  let V := U \ {0}
  let P := f ⁻¹' V
  let p : P → V := V.restrictPreimage f
  have hp : IsCoveringMap p := hCov.isCoveringMap_restrictPreimage
  have hV : IsOpen V := isOpen_ball.sdiff isClosed_singleton
  let _ : LocallyPathConnectedSpace V := hV.locallyPathConnectedSpace
  let _ : LocallyPathConnectedSpace P := hp.isLocalHomeomorph.locallyPathConnectedSpace
  have hfibre (z : V) : (p ⁻¹' {z}).Finite := by
    let _ := (hFin (z : ℂ) z.2).to_subtype
    exact Finite.of_injective (fun y : p ⁻¹' {z} => (⟨↑(y : P),
      congrArg Subtype.val y.2⟩ : f ⁻¹' {(z : ℂ)}))
      (fun y w h => Subtype.ext (Subtype.ext (congrArg (fun a : f ⁻¹' {(z : ℂ)} => (a : X)) h)))
  have hEx : E x = 0 := (hE hxE).symm.trans hx
  have h0 : (0 : ℂ) ∈ E.target ∩ U := ⟨hEx ▸ E.map_source hxE, mem_ball_self hR⟩
  obtain ⟨r, hr, hrSub⟩ := Metric.mem_nhds_iff.1
    ((E.open_target.inter isOpen_ball).mem_nhds h0)
  have hrR : r ≤ R := by
    by_contra! hn
    have hRr : (R : ℂ) ∈ ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hR.le]
      exact hn
    have hc := (hrSub hRr).2
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hR.le] at hc
    exact (lt_irrefl R) hc
  let S := ball (0 : ℂ) r \ {0}
  have hlocal (z : ℂ) (hz : z ∈ ball (0 : ℂ) r) : f (E.symm z) = z := by
    rw [hE (E.map_target (hrSub hz).1), E.right_inv (hrSub hz).1]
  let s₀ (z : S) : P := ⟨E.symm z, by
    change f (E.symm (z : ℂ)) ∈ V
    rw [hlocal z z.2.1]
    exact ⟨ball_subset_ball hrR z.2.1, z.2.2⟩⟩
  have hs₀ : Continuous s₀ := by
    apply Continuous.subtype_mk
    exact continuousOn_iff_continuous_domRestrict.1
      (E.symm.continuousOn.mono (fun z hz => (hrSub hz.1).1))
  obtain ⟨b, -⟩ := exists_surjective_fundamentalGroup_punctured_ball_inclusion hr hrR
  let W := connectedComponent (s₀ b)
  have hsW (z : S) : s₀ z ∈ W := by
    have hS : IsPathConnected S := isPathConnected_ball_sdiff_singleton
      (by simp [Complex.rank_real_complex]) (0 : ℂ) hr
    let _ : PathConnectedSpace S := isPathConnected_iff_pathConnectedSpace.1 hS
    exact (isPreconnected_range hs₀).subset_connectedComponent (mem_range_self b) (mem_range_self z)
  let s : C(S, W) := ⟨fun z => ⟨s₀ z, hsW z⟩, hs₀.subtype_mk hsW⟩
  let q : W → V := fun y => p y
  have hq : IsCoveringMap q := hp.domRestrict_of_isClopen hfibre isClopen_connectedComponent
  let _ : ConnectedSpace W := Subtype.connectedSpace isConnected_connectedComponent
  let _ : LocallyPathConnectedSpace W := isOpen_connectedComponent.locallyPathConnectedSpace
  let _ : PathConnectedSpace W := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨H, hH⟩ := exists_homeomorph_of_punctured_ball_section hr hrR hq
    (s := s) (fun z => hlocal z z.2.1)
  let i (z : V) : X := ((H.symm z : W) : P)
  have hi : Continuous i := continuous_subtype_val.comp (continuous_subtype_val.comp H.symm.continuous)
  have hiF (z : V) : f (i z) = (z : ℂ) := by
    change (p (↑(H.symm z) : P) : ℂ) = z
    rw [show p (↑(H.symm z) : P) = H (H.symm z) by rw [hH]]
    exact congrArg Subtype.val (H.apply_symm_apply z)
  classical
  let g (z : U) : X := if hz : (z : ℂ) = 0 then x else i ⟨z, z.2, hz⟩
  have hg₀ : g ⟨0, mem_ball_self hR⟩ = x := by simp [g]
  have hge (z : U) (hz : (z : ℂ) ∈ ball (0 : ℂ) r) : g z = E.symm z := by
    by_cases hzero : (z : ℂ) = 0
    · rw [show g z = x from dite_eq_left hzero, hzero, ← hEx, E.left_inv hxE]
    · let v : S := ⟨z, hz, hzero⟩
      have he : H (s v) = (⟨z, z.2, hzero⟩ : V) := by
        rw [hH]
        exact Subtype.ext (hlocal z hz)
      rw [show g z = i ⟨z, z.2, hzero⟩ from dite_eq_right hzero, ← he]
      change ((H.symm (H (s v)) : W) : P).1 = _
      rw [H.symm_apply_apply]
      rfl
  have hgc : Continuous g := by
    apply continuous_iff_continuousAt.2
    intro z
    by_cases hzero : (z : ℂ) = 0
    · have hN : ∀ᶠ w : U in 𝓝 z, (w : ℂ) ∈ ball (0 : ℂ) r :=
        continuous_subtype_val.continuousAt.eventually (isOpen_ball.mem_nhds
          (hzero ▸ mem_ball_self hr))
      have hE' : ContinuousAt (fun w : U => E.symm (w : ℂ)) z :=
        (E.continuousAt_symm (hzero.symm ▸ (hrSub (mem_ball_self hr)).1)).comp continuous_subtype_val.continuousAt
      exact hE'.congr (hN.mono fun w hw => (hge w hw).symm)
    · let N := {w : U | (w : ℂ) ≠ 0}
      have hNo : IsOpen N := isOpen_ne.preimage continuous_subtype_val
      let j : C(N, V) := ⟨fun w => ⟨(w : U), w.1.2, w.2⟩,
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
      have hc : ContinuousOn g N := by
        rw [continuousOn_iff_continuous_domRestrict]
        apply (hi.comp j.continuous).congr
        intro w
        change i ⟨(w : U), w.1.2, w.2⟩ = g (w : U)
        rw [show g (w : U) = i ⟨(w : U), w.1.2, w.2⟩ from dite_eq_right w.2]
      exact hc.continuousAt (hNo.mem_nhds hzero)
  have hfg (z : U) : f (g z) = (z : ℂ) := by
    by_cases hz : (z : ℂ) = 0
    · rw [show g z = x from dite_eq_left hz, hx, hz]
    · exact (congrArg f (dite_eq_right hz)).trans (hiF ⟨z, z.2, hz⟩)
  have hEmbed : IsEmbedding g := by
    apply IsEmbedding.of_comp (g := f) hgc hf
    have heq : f ∘ g = (Subtype.val : U → ℂ) := funext hfg
    rw [heq]
    exact IsEmbedding.subtypeVal
  exact ⟨⟨g, hgc⟩, hfg, hEmbed, hg₀⟩

end Thurston