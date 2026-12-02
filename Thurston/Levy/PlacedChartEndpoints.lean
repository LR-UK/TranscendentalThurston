module

public import Thurston.Levy.PlacedChartSheets

@[expose] public section

/-! # Computing a named chart sheet along its centre path and a chart arc -/

open Set Function Topology
open scoped unitInterval
noncomputable section

namespace Thurston

/-- A lift chosen through continuation to the centre gives the same
endpoint at every chart point as continuation along the centre path
followed by a chart arc. -/
theorem monodromy_placed_chart_endpoint
    {B X Y : Type*} [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Y]
    {K U : Set B} (hUK : U ⊆ K) (ψ : C(K, X)) {p : Y → X} (hp : IsCoveringMap p)
    {b : B} (hb : b ∈ K) (a : p ⁻¹' {ψ ⟨b, hb⟩}) {x z : U}
    (c : Path b (x : B)) (hc : ∀ t, c t ∈ K) (u : Path x z)
    (hcu : ∀ t, (c.trans (u.map continuous_subtype_val)) t ∈ K)
    (s : C(U, Y)) (hs : ∀ w : U, p (s w) = ψ ⟨w, hUK w.2⟩)
    (hcentre : s x = (hp.monodromy (Path.Homotopic.Quotient.mk
      (placedPath (hx := hb) (hy := hUK x.2) ψ c hc)) a : Y)) :
    (hp.monodromy (Path.Homotopic.Quotient.mk
      (placedPath (hx := hb) (hy := hUK z.2) ψ (c.trans (u.map continuous_subtype_val)) hcu)) a : Y) =
      s z := by
  let Ψ : C(U, X) := ψ.comp ⟨inclusion hUK, continuous_inclusion hUK⟩
  let γ := placedPath (hx := hb) (hy := hUK x.2) ψ c hc
  have heq : placedPath (hx := hb) (hy := hUK z.2) ψ (c.trans (u.map continuous_subtype_val)) hcu =
      γ.trans (u.map Ψ.continuous) := by
    ext t
    simp only [γ, Path.trans_apply, placedPath_apply]
    split_ifs <;> rfl
  have hx : hp.monodromy (Path.Homotopic.Quotient.mk γ) a = (⟨s x, hs x⟩ : p ⁻¹' {Ψ x}) :=
    Subtype.ext hcentre.symm
  rw [heq, Path.Homotopic.Quotient.mk_trans, hp.monodromy_trans_apply, hx]
  exact monodromy_image_path_through_section hp Ψ s (funext hs) u

end Thurston
