module

public import Thurston.Levy.UnramifiedCapInverse
public import Thurston.Obstruction.MarkedLocalDegree

@[expose] public section

/-! # Inverse discs in the original marking of a finite iterate -/

open Set Function Metric Topology TauCeti
noncomputable section
namespace Thurston

/-- In a centred coordinate on a cap with no other marked value, an
unramified preimage under a finite marked iterate has a degree-one
inverse disc extending across the centre and up to the chosen collar. -/
theorem exists_marked_cap_inverse_of_unramifiedAlong
    {X : Type*} [TopologicalSpace X] {f : X → X} (hf : Continuous f)
    (e : X → ℕ) (hlocal : ∀ x, IsLocalPowerAt f x (e x)) (A : Set X) {m : ℕ}
    (hCov : IsCoveringMapOn (f^[m]) Aᶜ)
    (hFin : ∀ y, ((f^[m]) ⁻¹' {y}).Finite)
    (χ : OpenPartialHomeomorph X ℂ) {R : ℝ} (hR : 0 < R)
    (hBall : ball (0 : ℂ) R ⊆ χ.target)
    (hMark : χ.symm '' (ball (0 : ℂ) R \ {0}) ⊆ Aᶜ)
    {x : X} (hx : f^[m] x = χ.symm 0) (hu : UnramifiedAlong f e m x) :
    ∃ g : C(↥(ball (0 : ℂ) R), X), (∀ z, f^[m] (g z) = χ.symm z) ∧
      IsEmbedding g ∧ g ⟨0, mem_ball_self hR⟩ = x := by
  let F := f^[m]
  have hF : Continuous F := hf.iterate m
  let D := χ.source
  let P := F ⁻¹' D
  have hP : IsOpen P := χ.open_source.preimage hF
  let v : P → D := D.restrictPreimage F
  let W := χ.target
  let ψ : D ≃ₜ W := χ.toHomeomorphSourceTarget
  let q : P → ℂ := Subtype.val ∘ ψ ∘ v
  have hq : Continuous q := continuous_subtype_val.comp (ψ.continuous.comp
    ((hF.comp continuous_subtype_val).subtype_mk fun z => z.2))
  have hCover : IsCoveringMapOn q (ball (0 : ℂ) R \ {0}) := by
    have hqW := (hCov.restrictPreimage D).homeomorph_comp ψ
    intro z hz
    let z' : W := ⟨z, hBall hz.1⟩
    have hz' : ψ.symm z' ∈ Subtype.val ⁻¹' Aᶜ := hMark ⟨z, hz, rfl⟩
    exact (IsEvenlyCovered.subtypeVal_comp W χ.open_target (hqW z' hz')).to_isEvenlyCovered_preimage
  have hFinite (z : ℂ) (hz : z ∈ ball (0 : ℂ) R \ {0}) : (q ⁻¹' {z}).Finite := by
    let _ := (hFin (χ.symm z)).to_subtype
    have hpoint (y : q ⁻¹' {z}) : F ((y : P) : X) = χ.symm z := by
      have hEq : χ (F ((y : P) : X)) = z := y.2
      exact (χ.left_inv (y : P).2).symm.trans (congrArg χ.symm hEq)
    exact Finite.of_injective (fun y : q ⁻¹' {z} => (⟨↑(y : P), hpoint y⟩ :
      F ⁻¹' {χ.symm z})) (fun y w he =>
        Subtype.ext (Subtype.ext (congrArg (fun z : F ⁻¹' {χ.symm z} => (z : X)) he)))
  have h0 : (0 : ℂ) ∈ W := hBall (mem_ball_self hR)
  have hx' : F x = χ.symm 0 := hx
  let x' : P := ⟨x, by change F x ∈ D; rw [hx']; exact χ.map_target h0⟩
  have hqx : q x' = 0 := by
    change χ (F x) = 0
    rw [hx', χ.right_inv h0]
  obtain ⟨L, hxL, hL⟩ := exists_openPartialHomeomorph_of_unramifiedAlong hlocal hu
  let P' := (⟨P, hP⟩ : TopologicalSpace.Opens X).openPartialHomeomorphSubtypeCoe ⟨x'⟩
  let E := P'.trans (L.trans χ)
  have hxE : x' ∈ E.source := by
    change (x' : P) ∈ P'.source ∧ (x : X) ∈ L.source ∩ L ⁻¹' D
    refine ⟨mem_univ _, hxL, ?_⟩
    change L x ∈ D
    rw [← hL hxL]
    exact x'.2
  have hE : EqOn q E E.source := by
    intro y hy
    change χ (F (y : X)) = χ (L (y : X))
    rw [show F (y : X) = L (y : X) from hL hy.2.1]
  obtain ⟨g, hg, hgE, hg₀⟩ := exists_inverse_disc_of_unramified_centre hq hR hCover hFinite hqx E hxE hE
  let g' : C(↥(ball (0 : ℂ) R), X) := ⟨fun z => (g z : X), continuous_subtype_val.comp g.continuous⟩
  refine ⟨g', fun z => ?_, IsEmbedding.subtypeVal.comp hgE, congrArg Subtype.val hg₀⟩
  have hEq : χ (F (g z : X)) = (z : ℂ) := hg z
  change F (g z : X) = χ.symm z
  rw [← hEq, χ.left_inv (g z).2]

end Thurston