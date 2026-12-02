module

public import Thurston.Levy.PlacedLoopClasses
public import TauCeti.Topology.Homotopy.Monodromy.Basic

@[expose] public section

/-! # Comparing two named chart sheets at an overlap point -/

open Set Filter Function Topology TauCeti
open scoped unitInterval
noncomputable section

namespace Thurston

/-- Two paths from the basepoint reach the same sheet exactly when the
loop obtained by returning along the second path closes. -/
theorem monodromy_endpoints_eq_iff_closed {X E : Type*}
    [TopologicalSpace X] [TopologicalSpace E] {p : E → X} (hp : IsCoveringMap p)
    {x y : X} (u v : Path.Homotopic.Quotient x y) (e : p ⁻¹' {x}) :
    hp.monodromy u e = hp.monodromy v e ↔ hp.monodromy (u.trans v.symm) e = e := by
  rw [hp.monodromy_trans_apply, ← coveringFiberEquiv_symm_apply hp v, Equiv.symm_apply_eq,
    coveringFiberEquiv_apply]

/-- The equality test at one chart overlap stabilises to the test in the
limiting cover once closed lifts of the comparison loop have stabilised.
Only the two fixed paths and a homotopy representing their comparison
loop need to fit in the compact placements. -/
theorem eventually_overlap_test_eq_of_placed_coverings
    {B E : Type*} [TopologicalSpace B] [TopologicalSpace E] {p : E → B} (hp : IsCoveringMap p)
    {b z : B} (a : p ⁻¹' {b}) (u v : Path b z)
    {X Y : ℕ → Type*} [∀ n, TopologicalSpace (X n)] [∀ n, TopologicalSpace (Y n)]
    (K : ℕ → Set B) (hK : ∀ L : Set B, IsCompact L → ∀ᶠ n in atTop, L ⊆ K n)
    (ψ : (n : ℕ) → C(K n, X n)) (hb : ∀ n, b ∈ K n)
    (π : (n : ℕ) → Y n → X n) (hπ : ∀ n, IsCoveringMap (π n))
    (e : (n : ℕ) → π n ⁻¹' {ψ n ⟨b, hb n⟩})
    (hstab : ∀ᶠ n in atTop,
      ((hπ n).monodromy (placedLoopClass K ψ hb n
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (u.trans v.symm)))).toPath (e n) = e n ↔
        hp.monodromy (Path.Homotopic.Quotient.mk (u.trans v.symm)) a = a)) :
    ∀ᶠ n in atTop, ∃ (hz : z ∈ K n) (hu : ∀ t, u t ∈ K n) (hv : ∀ t, v t ∈ K n),
      ((hπ n).monodromy (Path.Homotopic.Quotient.mk
        (placedPath (hx := hb n) (hy := hz) (ψ n) u hu)) (e n) =
        (hπ n).monodromy (Path.Homotopic.Quotient.mk
          (placedPath (hx := hb n) (hy := hz) (ψ n) v hv)) (e n) ↔
        hp.monodromy (Path.Homotopic.Quotient.mk u) a = hp.monodromy (Path.Homotopic.Quotient.mk v) a) := by
  let g := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (u.trans v.symm))
  have hg := eventually_placedLoopClass_eq_of_mk K ψ hb hK (g := g)
    (p := u.trans v.symm) rfl
  filter_upwards [hK (range u) (isCompact_range u.continuous),
    hK (range v) (isCompact_range v.continuous), hg, hstab] with n hun hvn hgn hsn
  have hu (t : I) : u t ∈ K n := hun (mem_range_self t)
  have hv (t : I) : v t ∈ K n := hvn (mem_range_self t)
  have hz : z ∈ K n := u.target ▸ hu 1
  refine ⟨hz, hu, hv, ?_⟩
  obtain ⟨hc, hgc⟩ := hgn
  let U := placedPath (hx := hb n) (hy := hz) (ψ n) u hu
  let V := placedPath (hx := hb n) (hy := hz) (ψ n) v hv
  have heq : placedPath (hx := hb n) (hy := hb n) (ψ n) (u.trans v.symm) hc =
      U.trans V.symm := by
    ext t
    simp only [U, V, Path.trans_apply, Path.symm_apply, placedPath_apply]
    split_ifs <;> rfl
  rw [monodromy_endpoints_eq_iff_closed (hπ n), monodromy_endpoints_eq_iff_closed hp,
    ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
    ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans]
  change (_ ↔ _) at hsn
  rw [hgc, heq] at hsn
  exact hsn

end Thurston
