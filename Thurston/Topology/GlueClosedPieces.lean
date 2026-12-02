module

public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public section

/-! # Pasting homeomorphisms along a finite closed cover -/

open Set Function Topology

namespace Thurston

private theorem exists_continuous_of_closed_pieces
    {I X Y : Type*} [Finite I] [TopologicalSpace X] [TopologicalSpace Y]
    (A : I → Set X) (hA : ∀ i, IsClosed (A i)) (hAc : (⋃ i, A i) = univ)
    (f : (i : I) → C(A i, Y))
    (hf : ∀ i j x (hi : x ∈ A i) (hj : x ∈ A j), f i ⟨x, hi⟩ = f j ⟨x, hj⟩) :
    ∃ F : C(X, Y), ∀ i (x : A i), F x = f i x := by
  classical
  have hcover (x : X) : ∃ i, x ∈ A i := mem_iUnion.1 (hAc.symm ▸ mem_univ x)
  choose index hindex using hcover
  let F (x : X) := f (index x) ⟨x, hindex x⟩
  have hF (i : I) (x : A i) : F x = f i x := hf (index x) i x (hindex x) x.2
  have hFc (i : I) : ContinuousOn F (A i) :=
    continuousOn_iff_continuous_domRestrict.2 ((f i).continuous.congr (fun x => (hF i x).symm))
  refine ⟨⟨F, continuous_iff_isClosed.2 fun C hC => ?_⟩, hF⟩
  have hpre (i : I) : IsClosed (F ⁻¹' C ∩ A i) := by
    obtain ⟨U, hU, hu⟩ := continuousOn_iff_isClosed.1 (hFc i) C hC
    rw [hu]
    exact hU.inter (hA i)
  have he : F ⁻¹' C = ⋃ i, F ⁻¹' C ∩ A i := by
    ext x
    constructor
    · intro hx
      exact mem_iUnion.2 ⟨index x, hx, hindex x⟩
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      exact hi.1
  rw [he]
  exact isClosed_iUnion_of_finite hpre

/-- Compatible homeomorphisms between corresponding pieces of two
finite closed covers paste to a homeomorphism of the whole spaces.
Compatibility is checked in both directions on the intersections. -/
theorem exists_homeomorph_of_finite_closed_pieces
    {I X Y : Type*} [Finite I] [TopologicalSpace X] [TopologicalSpace Y]
    (A : I → Set X) (B : I → Set Y) (hA : ∀ i, IsClosed (A i)) (hB : ∀ i, IsClosed (B i))
    (hAc : (⋃ i, A i) = univ) (hBc : (⋃ i, B i) = univ)
    (f : (i : I) → A i ≃ₜ B i)
    (hf : ∀ i j x (hi : x ∈ A i) (hj : x ∈ A j),
      (f i ⟨x, hi⟩ : Y) = (f j ⟨x, hj⟩ : Y))
    (hg : ∀ i j y (hi : y ∈ B i) (hj : y ∈ B j),
      ((f i).symm ⟨y, hi⟩ : X) = ((f j).symm ⟨y, hj⟩ : X)) :
    ∃ H : X ≃ₜ Y, (∀ i (x : A i), H x = (f i x : Y)) ∧
      ∀ i (y : B i), H.symm y = ((f i).symm y : X) := by
  obtain ⟨F, hF⟩ := exists_continuous_of_closed_pieces A hA hAc
    (fun i => ⟨fun x => (f i x : Y), continuous_subtype_val.comp (f i).continuous⟩) hf
  obtain ⟨G, hG⟩ := exists_continuous_of_closed_pieces B hB hBc
    (fun i => ⟨fun y => ((f i).symm y : X), continuous_subtype_val.comp (f i).symm.continuous⟩) hg
  have hinv (x : X) : G (F x) = x := by
    obtain ⟨i, hx⟩ := mem_iUnion.1 (hAc.symm ▸ mem_univ x)
    have hFx : F x = (f i ⟨x, hx⟩ : Y) := hF i ⟨x, hx⟩
    have hGx : G (f i ⟨x, hx⟩) = ((f i).symm (f i ⟨x, hx⟩) : X) := hG i _
    rw [hFx, hGx]
    exact congrArg Subtype.val ((f i).symm_apply_apply ⟨x, hx⟩)
  have hright (y : Y) : F (G y) = y := by
    obtain ⟨i, hy⟩ := mem_iUnion.1 (hBc.symm ▸ mem_univ y)
    have hGy : G y = ((f i).symm ⟨y, hy⟩ : X) := hG i ⟨y, hy⟩
    have hFy : F ((f i).symm ⟨y, hy⟩) = (f i ((f i).symm ⟨y, hy⟩) : Y) := hF i _
    rw [hGy, hFy]
    exact congrArg Subtype.val ((f i).apply_symm_apply ⟨y, hy⟩)
  exact ⟨⟨⟨F, G, hinv, hright⟩, F.continuous, G.continuous⟩, hF, hG⟩

end Thurston
