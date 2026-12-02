module

public import Thurston.Topology.CompactPathPlacements
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

@[expose] public section

/-! # Transport of based loop classes on compact parts of the limit -/

open Set Filter Function Topology
open scoped unitInterval
noncomputable section

namespace Thurston

variable {X : Type*} [TopologicalSpace X] {x : X}
  {Y : ℕ → Type*} [∀ n, TopologicalSpace (Y n)]
  (K : ℕ → Set X) (ψ : (n : ℕ) → C(K n, Y n)) (hx : ∀ n, x ∈ K n)

/-- Choose a path representing a based homotopy class. -/
def loopRepresentative (g : FundamentalGroup X x) : Path x x := Quotient.out g.toPath

private theorem mk_loopRepresentative (g : FundamentalGroup X x) :
    Path.Homotopic.Quotient.mk (loopRepresentative g) = g.toPath := Quotient.out_eq _

/-- The placed class is defined by the placed representative whenever that
representative fits in the current region. Values at earlier levels have
no effect on any eventual comparison for a fixed loop. -/
def placedLoopClass (n : ℕ) (g : FundamentalGroup X x) :
    FundamentalGroup (Y n) (ψ n ⟨x, hx n⟩) := by
  classical
  exact if h : ∀ t, loopRepresentative g t ∈ K n then
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (placedPath (ψ n) (loopRepresentative g) h))
    else 1

variable (hK : ∀ L : Set X, IsCompact L → ∀ᶠ n in atTop, L ⊆ K n)
include hK

/-- The placed class eventually agrees with that of any given representative,
since the compact image of a homotopy eventually lies in the placement. -/
theorem eventually_placedLoopClass_eq_of_mk {g : FundamentalGroup X x} {p : Path x x}
    (hp : Path.Homotopic.Quotient.mk p = g.toPath) :
    ∀ᶠ n in atTop, ∃ hn : ∀ t, p t ∈ K n, placedLoopClass K ψ hx n g =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (placedPath (ψ n) p hn)) := by
  have hh := Path.Homotopic.Quotient.eq.1 ((mk_loopRepresentative g).trans hp.symm)
  filter_upwards [eventually_placedPaths_homotopic K hK ψ hx hx hh] with n hn
  obtain ⟨h₁, h₂, he⟩ := hn
  refine ⟨h₂, ?_⟩
  unfold placedLoopClass
  rw [dite_eq_left h₁, Path.Homotopic.Quotient.eq.2 he]

/-- The identity loop class is preserved eventually. -/
theorem eventually_placedLoopClass_one :
    ∀ᶠ n in atTop, placedLoopClass K ψ hx n 1 = 1 := by
  filter_upwards [eventually_placedLoopClass_eq_of_mk K ψ hx hK
    (g := 1) (Path.Homotopic.Quotient.mk_refl x)] with n hn
  obtain ⟨hn, he⟩ := hn
  have hp : placedPath (hx := hx n) (hy := hx n) (ψ n) (Path.refl x) hn =
      Path.refl (ψ n ⟨x, hx n⟩) := by
    ext t
    rfl
  rw [he, hp, Path.Homotopic.Quotient.mk_refl]
  rfl

/-- Finite multiplication tests on a stable component agree eventually
with multiplication of the actual placed endpoint loop classes. -/
theorem eventually_placedLoopClass_mul (g h : FundamentalGroup X x) :
    ∀ᶠ n in atTop, placedLoopClass K ψ hx n (g * h) =
      placedLoopClass K ψ hx n g * placedLoopClass K ψ hx n h := by
  have hp : Path.Homotopic.Quotient.mk ((loopRepresentative h).trans (loopRepresentative g)) =
      (g * h).toPath := by
    rw [Path.Homotopic.Quotient.mk_trans, mk_loopRepresentative, mk_loopRepresentative] <;> rfl
  filter_upwards [eventually_placedLoopClass_eq_of_mk K ψ hx hK hp,
    eventually_placedLoopClass_eq_of_mk K ψ hx hK (mk_loopRepresentative g),
    eventually_placedLoopClass_eq_of_mk K ψ hx hK (mk_loopRepresentative h)] with n hprod hg hh
  obtain ⟨hprod, hp⟩ := hprod
  obtain ⟨hg, hge⟩ := hg
  obtain ⟨hh, hhe⟩ := hh
  have hpath : placedPath (hx := hx n) (hy := hx n) (ψ n)
      ((loopRepresentative h).trans (loopRepresentative g)) hprod =
      (placedPath (hx := hx n) (hy := hx n) (ψ n) (loopRepresentative h) hh).trans
        (placedPath (hx := hx n) (hy := hx n) (ψ n) (loopRepresentative g) hg) := by
    ext t
    simp only [Path.trans_apply, placedPath_apply]
    split_ifs <;> rfl
  rw [hp, hpath, hge, hhe, Path.Homotopic.Quotient.mk_trans] <;> rfl

end Thurston
