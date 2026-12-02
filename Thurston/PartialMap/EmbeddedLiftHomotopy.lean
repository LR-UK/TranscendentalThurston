module

public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section

/-! # Transport of embedded lifts under free homotopy -/

open Function

namespace IsCoveringMap

variable {A B E X : Type*} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

/-- Lift a homotopy of target maps after precomposing with a fixed parametrisation. -/
theorem exists_homotopic_lift_comp (hp : IsCoveringMap p)
    {g₀ g₁ : C(B, X)} (H : g₀.Homotopy g₁) (a : C(A, B)) {f₀ : C(A, E)}
    (hf₀ : p ∘ f₀ = g₀ ∘ a) :
    ∃ f₁ : C(A, E), ∃ F : f₀.Homotopy f₁,
      (∀ t z, p (F (t, z)) = H (t, a z)) ∧ p ∘ f₁ = g₁ ∘ a := by
  let K := H.compContinuousMap a
  have hK₀ (z : A) : K (0, z) = p (f₀ z) :=
    (K.apply_zero z).trans (congrFun hf₀ z).symm
  let F := hp.liftHomotopy K f₀ hK₀
  let f₁ : C(A, E) := F.comp ((ContinuousMap.const A (1 : unitInterval)).prodMk
    (ContinuousMap.id A))
  have hF (t : unitInterval) (z : A) : p (F (t, z)) = H (t, a z) := by
    change p (F (t, z)) = K (t, z)
    exact congrFun (hp.liftHomotopy_lifts K f₀ hK₀) (t, z)
  have hF₀ (z : A) : F (0, z) = f₀ z := hp.liftHomotopy_zero K f₀ hK₀ z
  have hf₁ : p ∘ f₁ = g₁ ∘ a :=
    funext fun z => (hF 1 z).trans (H.apply_one (a z))
  exact ⟨f₁, ⟨F, hF₀, fun _ => rfl⟩, hF, hf₁⟩

/-- Transporting a lift along a homotopy preserves injectivity if the final target
map is injective. In particular, this applies to simple lifts of powers of simple curves. -/
theorem exists_homotopic_injective_lift_comp (hp : IsCoveringMap p)
    {g₀ g₁ : C(B, X)} (H : g₀.Homotopy g₁) (a : C(A, B)) {f₀ : C(A, E)}
    (hf₀ : p ∘ f₀ = g₀ ∘ a) (hf₀inj : Injective f₀) (hg₁ : Injective g₁) :
    ∃ f₁ : C(A, E), ∃ F : f₀.Homotopy f₁,
      (∀ t z, p (F (t, z)) = H (t, a z)) ∧ Injective f₁ ∧ p ∘ f₁ = g₁ ∘ a := by
  obtain ⟨f₁, F, hF, hf₁⟩ := hp.exists_homotopic_lift_comp H a hf₀
  refine ⟨f₁, F, hF, ?_, hf₁⟩
  intro z w hzw
  have ha : a z = a w := hg₁ ((congrFun hf₁ z).symm.trans
    ((congrArg p hzw).trans (congrFun hf₁ w)))
  have heq : (fun t : unitInterval => F (t, z)) = fun t => F (t, w) :=
    hp.eq_of_comp_eq (by fun_prop) (by fun_prop)
      (funext fun t => (hF t z).trans ((congrArg (fun b => H (t, b)) ha).trans (hF t w).symm))
      1 ((F.apply_one z).trans (hzw.trans (F.apply_one w).symm))
  exact hf₀inj ((F.apply_zero z).symm.trans ((congrFun heq 0).trans (F.apply_zero w)))

end IsCoveringMap

