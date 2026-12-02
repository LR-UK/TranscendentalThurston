module

public import Jacobians.CanonicalForms.SerreOmega0
public import Jacobians.ProperDegree.ToSphereGeneral
public import TauCeti.Analysis.Complex.RiemannSurface.Degree

@[expose] public section

/-! # A meromorphic function with a prescribed sole pole -/

open Jacobians Jacobians.Dolbeault Module
open scoped Manifold ContDiff Topology
noncomputable section

namespace Thurston

/-- The Riemann–Roch dimension argument with the pole prescribed. -/
theorem exists_meromorphic_with_only_pole {X : Type*} [TopologicalSpace X]
    [T2Space X] [CompactSpace X] [ConnectedSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] (P : X) :
    ∃ f : MeromorphicFunction X, f.orderAtPoint P < 0 ∧
      ∀ x ≠ P, 0 ≤ f.orderAtPoint x := by
  classical
  obtain ⟨𝔘, _, hR⟩ := exists_realizableLerayCover (X := X)
  let D : Divisor X := Finsupp.single P ((𝔘.h1Dim 0 : ℤ) + 1)
  have hDnn (x : X) : 0 ≤ D x := by
    rw [show D = Finsupp.single P ((𝔘.h1Dim 0 : ℤ) + 1) from rfl, Finsupp.single_apply]
    split <;> positivity
  let q1 : lSysModule (X := X) D :=
    Submodule.Quotient.mk ⟨constOneMero, constOneMero_mem_linearSystem hDnn⟩
  have hq1 : q1 ≠ 0 := constOneMero_class_ne_zero hDnn
  have hfr : 1 < finrank ℂ (lSysModule (X := X) D) := by
    have h := two_le_lDim_largeEffective hR P
    change 2 ≤ finrank ℂ (lSysModule (X := X) D) at h
    exact h
  obtain ⟨y, hy⟩ := exists_linearIndependent_pair_of_one_lt_finrank hfr hq1
  obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  let f := (g : MeromorphicFunction X)
  have hNon : ¬ IsGermConstant f := by
    rintro ⟨c, hc⟩
    have he : (Submodule.Quotient.mk g : lSysModule (X := X) D) = c • q1 := by
      rw [show q1 = Submodule.Quotient.mk
          ⟨constOneMero, constOneMero_mem_linearSystem hDnn⟩ from rfl,
        ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, Submodule.submoduleOf,
        Submodule.mem_comap]
      intro x
      rw [MeromorphicFunction.orderW_eq_top_iff]
      filter_upwards [hc x] with z hz
      change f.toFun z - c * 1 = 0
      rw [hz]
      ring
    have hrel : c • q1 + (-1 : ℂ) • (Submodule.Quotient.mk g : lSysModule (X := X) D) = 0 := by
      rw [he]
      module
    exact one_ne_zero (neg_eq_zero.mp ((LinearIndependent.pair_iff.mp hy c (-1) hrel).2))
  have hAway (x : X) (hx : x ≠ P) : 0 ≤ f.orderW x := by
    have hg := g.2 x
    change (↑(-D x) : WithTop ℤ) ≤ f.orderW x at hg
    simpa [D, Finsupp.single_apply, Ne.symm hx] using hg
  have hPole : f.orderW P < 0 := by
    by_contra! h
    apply hNon
    apply germ_eq_const_of_mem_linearSystem_zero f
    intro x
    rcases eq_or_ne x P with rfl | hx
    · simpa using h
    · simpa using hAway x hx
  have hOrder (x : X) : f.orderAtPoint x = (f.orderW x).untop₀ := rfl
  refine ⟨f, ?_, ?_⟩
  · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (hPole.trans_le le_top).ne
    rw [← hn] at hPole
    rw [hOrder, ← hn, WithTop.untop₀_coe]
    exact_mod_cast hPole
  · intro x hx
    rw [hOrder]
    rcases eq_or_ne (f.orderW x) ⊤ with h | h
    · simp [h]
    · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp h
      have he := hAway x hx
      rw [← hn] at he
      rw [← hn, WithTop.untop₀_coe]
      exact_mod_cast he

end Thurston