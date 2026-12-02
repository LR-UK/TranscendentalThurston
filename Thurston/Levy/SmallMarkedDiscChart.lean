module

public import Thurston.Levy.CapEnlargements
public import TauCeti.Topology.OpenPartialHomeomorph.Constructions

@[expose] public section

/-! # An ambient chart just larger than a small marked disc -/

open Set Function Metric Topology

namespace Thurston

/-- Extend a closed embedded disc to an ambient chart while avoiding
every mark which was outside the closed disc. -/
theorem exists_ambient_chart_enlarging_marked_disc
    {X : Type*} [TopologicalSpace X] [T2Space X] {A : Set X} (hA : A.Finite)
    {f : ℂ → X} (hf : IsLocalHomeomorph f) (hi : InjOn f (closedBall 0 1)) :
    ∃ (r : ℝ) (e : OpenPartialHomeomorph ℂ X), 1 < r ∧
      e.source = ball 0 r ∧ e.target = f '' ball 0 r ∧
      (∀ z ∈ ball (0 : ℂ) r, e z = f z) ∧ e.target ∩ A ⊆ f '' closedBall 0 1 := by
  let Φ : Unit → ℂ → X := fun _ => f
  obtain ⟨ρ, hρ⟩ := exists_avoiding_cap_enlargements hA Φ (fun _ => hf) (fun _ => hi)
    (fun _ _ hn => (hn (Subsingleton.elim _ _)).elim)
  let r := ρ ()
  have hr : 1 < r := (hρ ()).1
  have hrpos : 0 < r := zero_lt_one.trans hr
  let g : ball (0 : ℂ) r → X := fun z => f z
  have ho : IsOpenMap g := hf.isOpenMap.comp isOpen_ball.isOpenMap_subtype_val
  have hg : IsOpenEmbedding g := IsOpenEmbedding.of_continuous_injective_isOpenMap
    (hf.continuous.comp continuous_subtype_val)
    (fun x y h => Subtype.ext ((hρ ()).2.1 (ball_subset_closedBall x.2) (ball_subset_closedBall y.2) h)) ho
  obtain ⟨e, hS, he⟩ := OpenPartialHomeomorph.exists_source_eq_of_isOpenEmbedding isOpen_ball hg
    ⟨0, mem_ball_self hrpos⟩
  have hT : e.target = f '' ball (0 : ℂ) r := by
    rw [← e.image_source_eq_target, hS]
    exact image_congr fun z hz => he ⟨z, hz⟩
  exact ⟨r, e, hr, hS, hT, fun z hz => he ⟨z, hz⟩, hT.symm ▸ (hρ ()).2.2.2⟩

end Thurston
