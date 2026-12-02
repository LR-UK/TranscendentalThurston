module

public import Thurston.PartialMap.MarkedLifts
public import Thurston.PartialMap.MarkedLiftTransport

@[expose] public section

/-! # Conjugate coverings count the same closed curve lifts -/

open Set Function

noncomputable section

namespace Thurston.ClosedCircleLiftImage

variable {E X E' X' : Type*} [TopologicalSpace E] [TopologicalSpace X]
  [TopologicalSpace E'] [TopologicalSpace X'] {p : E → X} {p' : E' → X'}
  {β : C(Circle, X)}

/-- Conjugacy of covering projections gives a bijection of closed lift images,
preserving each image under the source homeomorphism. -/
def equivMapHomeomorph (T : E ≃ₜ E') (U : X ≃ₜ X') (h : p' ∘ T = U ∘ p) :
    ClosedCircleLiftImage p β ≃ ClosedCircleLiftImage p' ((U : C(X, X')).comp β) :=
  Equiv.ofBijective (fun C =>
    ⟨T '' C.1, C.choose.mapHomeomorph T U h, by rw [ClosedCircleLift.range_mapHomeomorph, C.range_choose]⟩)
    (by
      constructor
      · intro C C' he
        have he' : T '' C.1 = T '' C'.1 := congrArg Subtype.val he
        exact Subtype.ext (T.injective.image_injective he')
      · intro C
        have h' : p ∘ T.symm = U.symm ∘ p' := by
          funext y
          have he := congrFun h (T.symm y)
          change p' (T (T.symm y)) = U (p (T.symm y)) at he
          rw [T.apply_symm_apply] at he
          change p (T.symm y) = U.symm (p' y)
          exact (U.symm_apply_eq.2 he).symm
        have heq : (U.symm : C(X', X)).comp ((U : C(X, X')).comp β) = β := by
          ext t
          exact U.symm_apply_apply (β t)
        let L := C.choose.mapHomeomorph T.symm U.symm h'
        let K : ClosedCircleLift p β := heq ▸ L
        have hK : range K.loop = range L.loop := by
          have H : ∀ {α δ : C(Circle, X)} (e : α = δ) (M : ClosedCircleLift p α),
              range (e ▸ M : ClosedCircleLift p δ).loop = range M.loop := by
            intro α δ e M
            subst δ
            rfl
          exact H heq L
        refine ⟨⟨T.symm '' C.1, K, hK.trans ?_⟩, Subtype.ext ?_⟩
        · exact (ClosedCircleLift.range_mapHomeomorph C.choose T.symm U.symm h').trans
            (congrArg (fun S : Set E' => T.symm '' S) C.range_choose)
        · change T '' (T.symm '' C.1) = C.1
          rw [image_image]
          exact image_congr (fun x _ => T.apply_symm_apply x) |>.trans (image_id _))

/-- Conjugacy preserves the degree and the transported free homotopy class. -/
theorem degree_homotopic_equivMapHomeomorph (T : E ≃ₜ E') (U : X ≃ₜ X')
    (h : p' ∘ T = U ∘ p) (cov : IsCoveringMap p') (hβ : Injective β)
    (C : ClosedCircleLiftImage p β) :
    ((equivMapHomeomorph T U h C).choose.degree = C.choose.degree) ∧
      ((T : C(E, E')).comp C.choose.loop).Homotopic (equivMapHomeomorph T U h C).choose.loop := by
  let K := equivMapHomeomorph T U h C
  let L := C.choose.mapHomeomorph T U h
  have hR : range K.choose.loop = range L.loop := by
    rw [K.range_choose, ClosedCircleLift.range_mapHomeomorph, C.range_choose]
    rfl
  have hβ' : Injective ((U : C(X, X')).comp β) := U.injective.comp hβ
  exact ⟨ClosedCircleLift.degree_eq_of_range_eq cov hβ' hR,
    ClosedCircleLift.homotopic_of_range_eq cov hβ' hR⟩

end Thurston.ClosedCircleLiftImage
