module

public import Mathlib.Topology.LocalAtTarget
public import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public section

/-! # Filling a punctured coordinate through closed projections -/

open Set Function Filter Topology

namespace Thurston

/-- A lift through a closed map is continuous at a point where the
target value has a singleton fibre, provided the composite is continuous. -/
theorem continuousAt_of_closed_projection_singleton
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {F : X → Y} {g : Y → Z} {x : X} (hg : IsClosedMap g)
    (hF : ContinuousAt (g ∘ F) x)
    (h : g ⁻¹' {g (F x)} = {F x}) : ContinuousAt F x := by
  apply tendsto_def.2
  intro V hV
  obtain ⟨U, hUV, hU, hxU⟩ := mem_nhds_iff.1 hV
  have hno : g (F x) ∉ g '' Uᶜ := by
    rintro ⟨y, hy, he⟩
    have hy' : y ∈ g ⁻¹' {g (F x)} := he
    rw [h, mem_singleton_iff] at hy'
    exact hy (hy'.symm ▸ hxU)
  have hN := hF.preimage_mem_nhds ((hg _ hU.isClosed_compl).isOpen_compl.mem_nhds hno)
  exact mem_of_superset hN fun w hw => hUV (by
    by_contra hn
    exact hw ⟨F w, hn, rfl⟩)

/-- A homeomorphism between punctured spaces commuting with closed
continuous projections extends over both singleton fibres. -/
theorem exists_homeomorph_extending_punctured_coordinate
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [T1Space X] [T1Space Y] {a : X} {b : Y} {p : X → Z} {q : Y → Z}
    (hp : Continuous p) (hq : Continuous q) (hpcl : IsClosedMap p) (hqcl : IsClosedMap q)
    (ha : p ⁻¹' {p a} = {a}) (hb : q ⁻¹' {q b} = {b}) (hab : p a = q b)
    (e : ({a}ᶜ : Set X) ≃ₜ ({b}ᶜ : Set Y))
    (he : ∀ x : ({a}ᶜ : Set X), q (e x) = p x) :
    ∃ E : X ≃ₜ Y, E a = b ∧ (∀ x : ({a}ᶜ : Set X), E x = (e x : Y)) ∧ q ∘ E = p := by
  classical
  let F (x : X) : Y := if hx : x ∈ ({a}ᶜ : Set X) then e ⟨x, hx⟩ else b
  let G (y : Y) : X := if hy : y ∈ ({b}ᶜ : Set Y) then e.symm ⟨y, hy⟩ else a
  have hFa : F a = b := dite_eq_right (by simp)
  have hGb : G b = a := dite_eq_right (by simp)
  have hF (x : ({a}ᶜ : Set X)) : F x = (e x : Y) := dite_eq_left x.2
  have hG (y : ({b}ᶜ : Set Y)) : G y = (e.symm y : X) := dite_eq_left y.2
  have hFq : q ∘ F = p := by
    funext x
    rcases eq_or_ne x a with rfl | hx
    · exact (congrArg q hFa).trans hab.symm
    · exact (congrArg q (hF ⟨x, hx⟩)).trans (he ⟨x, hx⟩)
  have hGp : p ∘ G = q := by
    funext y
    rcases eq_or_ne y b with rfl | hy
    · exact (congrArg p hGb).trans hab
    · let z : ({b}ᶜ : Set Y) := ⟨y, hy⟩
      exact (congrArg p (hG z)).trans ((he (e.symm z)).symm.trans
        (congrArg (fun z : ({b}ᶜ : Set Y) => q z) (e.apply_symm_apply z)))
  have hFc : Continuous F := by
    apply continuous_iff_continuousAt.2
    intro x
    rcases eq_or_ne x a with rfl | hx
    · apply continuousAt_of_closed_projection_singleton hqcl (hFq.symm ▸ hp.continuousAt)
      rwa [hFa]
    · have hOn : ContinuousOn F ({a}ᶜ : Set X) := continuousOn_iff_continuous_domRestrict.2
        ((continuous_subtype_val.comp e.continuous).congr fun x => (hF x).symm)
      exact hOn.continuousAt (isOpen_compl_singleton.mem_nhds hx)
  have hGc : Continuous G := by
    apply continuous_iff_continuousAt.2
    intro y
    rcases eq_or_ne y b with rfl | hy
    · apply continuousAt_of_closed_projection_singleton hpcl (hGp.symm ▸ hq.continuousAt)
      rwa [hGb]
    · have hOn : ContinuousOn G ({b}ᶜ : Set Y) := continuousOn_iff_continuous_domRestrict.2
        ((continuous_subtype_val.comp e.symm.continuous).congr fun y => (hG y).symm)
      exact hOn.continuousAt (isOpen_compl_singleton.mem_nhds hy)
  have hGF : LeftInverse G F := by
    intro x
    rcases eq_or_ne x a with rfl | hx
    · rw [hFa, hGb]
    · rw [hF ⟨x, hx⟩, hG]
      exact congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)
  have hFG : RightInverse G F := by
    intro y
    rcases eq_or_ne y b with rfl | hy
    · rw [hGb, hFa]
    · rw [hG ⟨y, hy⟩, hF]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)
  let E : X ≃ₜ Y :=
    { toFun := F, invFun := G, left_inv := hGF, right_inv := hFG,
      continuous_toFun := hFc, continuous_invFun := hGc }
  exact ⟨E, hFa, hF, hFq⟩

end Thurston
