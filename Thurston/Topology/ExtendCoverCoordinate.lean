module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public section

/-! # Extending a covering coordinate over marked singleton fibres -/

open Set Filter Function Topology

namespace Thurston

/-- A covering coordinate on the complement extends over a closed marked
set when the model has singleton fibres over the images of the marks.
Continuity at a mark follows from closedness of the model map. -/
theorem exists_homeomorph_extending_cover_coordinate
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {A : Set X} (hA : IsClosed A) {f g : X → X}
    (hf : Continuous f) (hg : Continuous g)
    (e : ↥Aᶜ ≃ₜ ↥Aᶜ) (he : ∀ x : ↥Aᶜ, g (e x) = f x)
    (hend : ∀ a ∈ A, g ⁻¹' {f a} = {a}) :
    ∃ E : X ≃ₜ X, (∀ a ∈ A, E a = a) ∧ (∀ x : ↥Aᶜ, E x = (e x : X)) ∧
      g ∘ E = f := by
  classical
  let E (x : X) : X := if hx : x ∈ Aᶜ then (e ⟨x, hx⟩ : X) else x
  have hfix (x : X) (hx : x ∈ A) : E x = x := dif_neg (fun h => h hx)
  have hcomp (x : ↥Aᶜ) : E x = (e x : X) := dif_pos x.2
  have hcomm (x : X) : g (E x) = f x := by
    by_cases hx : x ∈ A
    · rw [hfix x hx]
      show x ∈ g ⁻¹' {f x}
      simp [hend x hx]
    · exact (congrArg g (hcomp ⟨x, hx⟩)).trans (he ⟨x, hx⟩)
  have hcOn : ContinuousOn E Aᶜ :=
    continuousOn_iff_continuous_restrict.2
      ((continuous_subtype_val.comp e.continuous).congr fun x => (hcomp x).symm)
  have hc : Continuous E := by
    apply continuous_iff_continuousAt.2
    intro x
    by_cases hx : x ∈ A
    swap
    · exact hcOn.continuousAt (hA.isOpen_compl.mem_nhds hx)
    change Tendsto E (𝓝 x) (𝓝 (E x))
    rw [hfix x hx]
    apply tendsto_def.2
    intro V hV
    obtain ⟨U, hUV, hU, hxU⟩ := mem_nhds_iff.1 hV
    have hno : f x ∉ g '' Uᶜ := by
      rintro ⟨y, hyU, hy⟩
      have hyx : y ∈ g ⁻¹' {f x} := hy
      rw [hend x hx] at hyx
      exact hyU (mem_singleton_iff.1 hyx ▸ hxU)
    have hopen : IsOpen (g '' Uᶜ)ᶜ := (hg.isClosedMap _ hU.isClosed_compl).isOpen_compl
    have hn : f ⁻¹' (g '' Uᶜ)ᶜ ∈ 𝓝 x := hf.continuousAt (hopen.mem_nhds hno)
    refine mem_of_superset hn fun y hy => hUV ?_
    by_contra hEy
    exact hy ⟨E y, hEy, hcomm y⟩
  have hinj : Injective E := by
    intro x y hxy
    by_cases hx : x ∈ A
    · by_cases hy : y ∈ A
      · simpa only [hfix x hx, hfix y hy] using hxy
      · rw [hfix x hx, hcomp ⟨y, hy⟩] at hxy
        exact ((e ⟨y, hy⟩).2 (hxy ▸ hx)).elim
    · by_cases hy : y ∈ A
      · rw [hcomp ⟨x, hx⟩, hfix y hy] at hxy
        exact ((e ⟨x, hx⟩).2 (hxy.symm ▸ hy)).elim
      · have hh : e ⟨x, hx⟩ = e ⟨y, hy⟩ := Subtype.ext
          ((hcomp ⟨x, hx⟩).symm.trans (hxy.trans (hcomp ⟨y, hy⟩)))
        exact congrArg Subtype.val (e.injective hh)
  have hsurj : Surjective E := by
    intro y
    by_cases hy : y ∈ A
    · exact ⟨y, hfix y hy⟩
    · exact ⟨e.symm ⟨y, hy⟩, (hcomp _).trans (congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩))⟩
  exact ⟨(Equiv.ofBijective E ⟨hinj, hsurj⟩).toHomeomorphOfContinuousClosed hc hc.isClosedMap,
    hfix, hcomp, funext hcomm⟩

end Thurston
