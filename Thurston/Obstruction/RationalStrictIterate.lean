module

public import Thurston.Obstruction.FinitePullbackStrict
public import Thurston.Obstruction.MarkedSphereRamification
public import Thurston.Teichmuller.TotalPullbackIterate
public import Thurston.Teichmuller.TotalIterateHyp

@[expose] public section

/-! # Strict decrease of an iterate for a marked branched sphere cover -/

open Set Filter Function Topology LiZhongQC SurfaceDynamics TauCeti TauCeti.RiemannSurface
open scoped Manifold ContDiff

noncomputable section

namespace Thurston.TeichM

universe u

local instance : ChartedSpace ℂ (OnePoint ℂ) := OnePoint.instChartedSpace

variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S} {f : LocalMap S}

/-- Outside the four-point parabolic orbifold exception, an iterate
of the marked pullback strictly decreases distances. Riemann–Hurwitz
is applied to a holomorphic sphere representative with independent
source and target coordinates. The local ramification and orbifold
condition are defined for the original marked endomorphism. -/
theorem exists_strictlyDecreasing_pullback_iterate_of_sphere_model
    (hg : HasGenus S 0) (hex : ¬ IsExceptionalType 0 A.card 0)
    (h : PullbackHyp (A : Set S) f) (hfull : (f.source : Set S) = univ)
    (e : S → ℕ) (hlocal : ∀ x, IsLocalPowerAt f.totalize x (e x))
    (α β : S ≃ₜ OnePoint ℂ) (g : FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ))
    (hEq : ∀ x, g (β x) = α (f.totalize x)) (hd : 2 ≤ degree g)
    (hbranch : ∀ x, 1 < e x → f.totalize x ∈ A)
    (horb : ¬ HasOrbifoldSignature2222 f.totalize e) :
    ∃ m : ℕ, 0 < m ∧ StrictlyDecreasesDist ((pullbackM hg hex h)^[m]) := by
  have hfwd : ∀ x ∈ A, f.totalize x ∈ A := by
    intro x hx
    have hxF : x ∈ f.source := by
      change x ∈ (f.source : Set S)
      rw [hfull]
      exact mem_univ x
    rw [f.totalize_eq hxF]
    exact h.forward ⟨x, hxF⟩ hx
  obtain ⟨m, hm, hfour⟩ := exists_unramified_preimage_outside_marks_of_four_of_sphere_model
    f.totalize e hlocal α β g hEq A hd hfwd hbranch horb
  have hfib (y : S) : (f.totalize ⁻¹' {y}).Finite := by
    have he : f.totalize ⁻¹' {y} = β ⁻¹' (g ⁻¹' {α y}) := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, hEq, α.injective.eq_iff]
    rw [he]
    exact (g.finite_fiber (α y)).preimage β.injective.injOn
  let F := iterateLocalMap f h.continuous m
  have hF : (F.source : Set S) = univ := iterateLocalMap_source_eq_univ hfull h.continuous
  have hFt : F.totalize = f.totalize^[m] := iterateLocalMap_totalize hfull h.continuous
  have H : PullbackHyp (A : Set S) F := h.iterate_total hg hex hfull hfib m
  have hfin : (F.totalize ⁻¹' (A : Set S)).Finite := by
    rw [hFt]
    exact finite_preimage_iterate_of_finite_fibres hfib A.finite_toSet m
  have hFourF (B : Finset S) (hBA : B ⊆ A) (hB : B.card = 4) :
      ∃ a ∈ B, ∃ x : S, x ∉ A ∧ F.totalize x = a ∧
        ∃ N ∈ 𝓝 x, InjOn F.totalize N := by
    obtain ⟨a, ha, x, hx, hxa, hxu⟩ := hfour B hBA hB
    obtain ⟨E, hEx, hE⟩ := exists_openPartialHomeomorph_of_unramifiedAlong hlocal hxu
    rw [hFt]
    refine ⟨a, ha, x, hx, hxa, E.source, E.open_source.mem_nhds hEx, ?_⟩
    intro y hy z hz he
    exact E.injOn hy hz ((hE hy).symm.trans (he.trans (hE hz)))
  have heM : pullbackM hg hex H = (pullbackM hg hex h)^[m] :=
    Teich.pullback_eq_iterate_total h hfull H hF hFt
  refine ⟨m, hm, ?_⟩
  rw [← heM]
  exact strictlyDecreasesDist_pullback_of_four_mark_preimages hg hex H hF hfin hFourF

end Thurston.TeichM
