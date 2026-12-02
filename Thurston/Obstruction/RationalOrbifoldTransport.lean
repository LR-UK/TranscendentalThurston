module

public import Thurston.Obstruction.FourMarkPreimages

@[expose] public section

/-! # Marked coordinate changes preserve the exceptional sphere signature -/

open Set Function

namespace Thurston

/-- When the two markings agree on the marked forward-invariant set,
they identify the postcritical orbit and preserve the sphere signature
`(2, 2, 2, 2)`. -/
theorem hasOrbifoldSignature2222_iff_of_marked_coordinates
    {X Y : Type*} {A : Finset X} {f : X → X} {g : Y → Y}
    {d : X → ℕ} {e : Y → ℕ} (α β : X ≃ Y)
    (hAgree : ∀ x ∈ A, α x = β x)
    (hMap : ∀ x, g (β x) = α (f x)) (hDegree : ∀ x, e (β x) = d x)
    (hBranch : ∀ x, 1 < d x → f x ∈ A) (hForward : ∀ x ∈ A, f x ∈ A) :
    HasOrbifoldSignature2222 f d ↔ HasOrbifoldSignature2222 g e := by
  classical
  have hIter (x : X) (hx : x ∈ A) (n : ℕ) :
      g^[n] (β x) = β (f^[n] x) := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hMap,
        hAgree _ (hForward x hx), ih _ (hForward x hx)]
  have hPost (x : X) : IsPostcriticalPoint f d x ↔ IsPostcriticalPoint g e (β x) := by
    constructor
    · rintro ⟨c, n, hc, rfl⟩
      refine ⟨β c, n, by rwa [hDegree], ?_⟩
      rw [hMap, hAgree _ (hBranch c hc), hIter _ (hBranch c hc)]
    · rintro ⟨w, n, hw, he⟩
      obtain ⟨c, rfl⟩ := β.surjective w
      rw [hDegree] at hw
      rw [hMap, hAgree _ (hBranch c hw), hIter _ (hBranch c hw)] at he
      exact ⟨c, n, hw, β.injective he⟩
  have hFin (B : Finset X) (x : X) : β x ∈ B.image β ↔ x ∈ B :=
    ⟨fun h => by
      obtain ⟨y, hy, he⟩ := Finset.mem_image.1 h
      exact β.injective he ▸ hy,
      fun h => Finset.mem_image.2 ⟨x, h, rfl⟩⟩
  constructor
  · rintro ⟨B, hB, hP, hCrit, hReg⟩
    refine ⟨B.image β, (Finset.card_image_of_injective B β.injective).trans hB, ?_, ?_, ?_⟩
    · intro y
      obtain ⟨x, rfl⟩ := β.surjective y
      exact (hFin B x).trans ((hP x).trans (hPost x))
    · intro y hy
      obtain ⟨x, rfl⟩ := β.surjective y
      rw [hDegree] at hy ⊢
      exact hCrit x hy
    · intro y hy
      obtain ⟨x, rfl⟩ := β.surjective y
      rw [hDegree]
      exact hReg x ((hFin B x).1 hy)
  · rintro ⟨B, hB, hP, hCrit, hReg⟩
    have hMem (x : X) : x ∈ B.image β.symm ↔ β x ∈ B := by
      constructor
      · intro h
        obtain ⟨y, hy, he⟩ := Finset.mem_image.1 h
        have hEq : y = β x := (β.symm_apply_eq.1 he)
        exact hEq ▸ hy
      · intro h
        exact Finset.mem_image.2 ⟨β x, h, β.symm_apply_apply x⟩
    refine ⟨B.image β.symm, (Finset.card_image_of_injective B β.symm.injective).trans hB,
      fun x => (hMem x).trans ((hP (β x)).trans (hPost x).symm), ?_, ?_⟩
    · intro x hx
      rw [← hDegree]
      exact hCrit (β x) (by rwa [hDegree])
    · intro x hx
      rw [← hDegree]
      exact hReg (β x) ((hMem x).1 hx)

end Thurston