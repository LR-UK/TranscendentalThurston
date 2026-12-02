module

public import Thurston.Levy.CapFirstExit
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # The final entry into a cap collar before reaching its central circle -/

open Set Filter Topology

namespace Thurston

/-- A path that starts outside an open region and later enters it
has a last entry point on the frontier, with the following segment
inside the region. -/
theorem exists_last_entry_frontier
    {X : Type*} [TopologicalSpace X] {G : ℝ → X} (hG : Continuous G)
    {V : Set X} (hV : IsOpen V) {a b : ℝ} (hab : a ≤ b) (ha : G a ∉ V) (hb : G b ∈ V) :
    ∃ t, a ≤ t ∧ t < b ∧ G t ∈ frontier V ∧ MapsTo G (Ioc t b) V := by
  let F (t : ℝ) := G (a + b - t)
  have hF : Continuous F := hG.comp (continuous_const.sub continuous_id)
  have hFa : F a = G b := congrArg G (by ring)
  have hFb : F b = G a := congrArg G (by ring)
  obtain ⟨u, hau, hub, hfront, hBefore⟩ :=
    exists_first_exit_frontier hF hV hab (hFa.symm ▸ hb) (hFb.symm ▸ ha)
  refine ⟨a + b - u, by linarith, by linarith, hfront, ?_⟩
  intro v hv
  have hv' : a + b - v ∈ Ico a u := ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have he := hBefore hv'
  change G (a + b - (a + b - v)) ∈ V at he
  convert he using 1
  ring

end Thurston
