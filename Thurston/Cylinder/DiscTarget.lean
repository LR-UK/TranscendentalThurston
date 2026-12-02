module

public import Thurston.MS.HoloDiscCover
public import Mathlib.Analysis.Complex.Liouville

@[expose] public section

/-! # Entire maps to a surface with a holomorphic disc cover -/

open Set Filter Metric Topology
open scoped Manifold

namespace Thurston.MS.IsHoloDiscCover

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {A : Set X} {π : ℂ → X}

/-- An entire map with image in the disc-covered punctured surface is constant. -/
theorem exists_const_of_mdifferentiable (hπ : IsHoloDiscCover A π) {f : ℂ → X}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hA : ∀ z, f z ∉ A) :
    ∃ x, ∀ z, f z = x := by
  obtain ⟨w, hw, hπw⟩ := hπ.surj (f 0) (hA 0)
  obtain ⟨G, hG, h, -⟩ := hπ.exists_lift isOpen_univ (convex_univ (𝕜 := ℝ))
    hf.continuous.continuousOn (fun z _ => hA z) (mem_univ (0 : ℂ)) hw hπw
  have hGc : Continuous G := continuousOn_univ.mp hG
  have hd : Differentiable ℂ G := fun z => hπ.differentiableAt_of_lift hGc.continuousAt
    (h z (mem_univ _)).1 (Eventually.of_forall fun u => (h u (mem_univ _)).2) (hf z)
  have hb : Bornology.IsBounded (range G) :=
    isBounded_ball.subset (range_subset_iff.2 fun z => mem_ball_zero_iff.2 (h z (mem_univ _)).1)
  obtain ⟨v, hv⟩ := hd.exists_const_forall_eq_of_bounded hb
  exact ⟨π v, fun z => (h z (mem_univ _)).2.symm.trans (congrArg π (hv z))⟩

end Thurston.MS.IsHoloDiscCover
