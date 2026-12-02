module

public import Thurston.Foliation.Basic
public import Thurston.PartialMap.EmbeddedLiftHomotopy

@[expose] public section

/-! # An inessential target has no essential closed lift -/

open Set Function

namespace Thurston

variable {E X Z : Type*} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace Z]

/-- A closed lift of any power of a nullhomotopic loop is nullhomotopic,
also after inclusion in the ambient marked surface. -/
theorem not_essential_of_lift_of_not_essential {p : E → X} (cov : IsCoveringMap p)
    (i : C(E, Z)) {a : C(Circle, E)} {β : C(Circle, X)} (s : C(Circle, Circle))
    (hproj : p ∘ a = β ∘ s) (hβ : ¬ IsEssentialLoop β) :
    ¬ IsEssentialLoop (i.comp a) := by
  classical
  obtain ⟨x, hx⟩ : ∃ x : X, β.Homotopic (ContinuousMap.const Circle x) := by
    simpa only [IsEssentialLoop, not_forall, not_not] using hβ
  obtain ⟨H⟩ := hx
  obtain ⟨b, F, -, hPb⟩ := cov.exists_homotopic_lift_comp H s hproj
  have hconst : b = ContinuousMap.const Circle (b 1) := by
    ext z
    exact cov.const_of_comp b.continuous (fun v w =>
      (congrFun hPb v).trans (congrFun hPb w).symm) z 1
  have h : (i.comp a).Homotopic (i.comp b) := (ContinuousMap.Homotopic.refl i).comp ⟨F⟩
  rw [hconst] at h
  intro hess
  exact hess (i (b 1)) h

end Thurston

