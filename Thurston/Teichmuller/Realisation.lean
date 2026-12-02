module

public import Thurston.Teichmuller.Pullback
public import Thurston.Teichmuller.QCCalculus

@[expose] public section

/-! # Holomorphic realisations and marked fixed points (§1, §2)

The manuscript (introduction) defines a **holomorphic realisation** of `f : W → S` relative to
`A` as:
- a compact Riemann surface `X`;
- a holomorphic map `h : U → X` on an open subset of `X`;
- quasiconformal homeomorphisms `φ, ψ : S → X`, isotopic relative to `A`,

such that `U = ψ(W)` and `φ ∘ f = h ∘ ψ` on `W`. Moreover `ψ` is conformal almost everywhere on
`S ∖ W`.

Since `ψ` is a homeomorphism, `h` is determined on `U = ψ(W)` by `h = φ ∘ f ∘ ψ⁻¹`.
`HolomorphicRealisation` therefore records the holomorphy of `φ ∘ f ∘ ψ⁻¹` on `ψ(W)`. Compactness
of `X` is automatic, since `X` is homeomorphic to `S`.

**Theorem** (`nonempty_holomorphicRealisation_iff`). `f` has a holomorphic realisation iff some
marked structure is equivalent to one of its marked pullbacks. This is the manuscript's "`σX = X`
precisely when the two markings can be taken to represent the same point". Isotopy relative to
`A` follows the maintainer's convention.
-/

universe u

open Set Function SurfaceDynamics
open scoped Manifold ContDiff

namespace Thurston

variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S]

/-- A **holomorphic realisation** of `f` relative to `A`. -/
structure HolomorphicRealisation (f : LocalMap S) (A : Set S) where
  /-- The Riemann surface `X`. -/
  carrier : Type u
  [instTopologicalSpace : TopologicalSpace carrier]
  [instChartedSpace : ChartedSpace ℂ carrier]
  [instIsManifold : IsManifold 𝓘(ℂ) ω carrier]
  /-- The marking `φ` of the target. -/
  markTarget : S ≃ₜ carrier
  /-- The marking `ψ` of the source. -/
  markSource : S ≃ₜ carrier
  markTarget_qc : IsQuasiconformal markTarget
  markSource_qc : IsQuasiconformal markSource
  /-- `φ` and `ψ` are isotopic relative to `A`. -/
  isotopic : IsotopicToIdRel A (markSource.trans markTarget.symm)
  /-- `h = φ ∘ f ∘ ψ⁻¹` is holomorphic on `U = ψ(W)`. -/
  holomorphic : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (markTarget ∘ f.totalize ∘ markSource.symm)
    (markSource '' (f.source : Set S))
  /-- `ψ` is conformal almost everywhere on `S ∖ W`. -/
  conformal : IsConformalAEOn markSource (f.source : Set S)ᶜ

attribute [instance] HolomorphicRealisation.instTopologicalSpace
  HolomorphicRealisation.instChartedSpace HolomorphicRealisation.instIsManifold

/-- **Realisations are marked fixed points.** `f` has a holomorphic realisation iff some marked
structure is equivalent, relative to `A`, to a marked pullback of itself. -/
theorem nonempty_holomorphicRealisation_iff (f : LocalMap S) (A : Set S) :
    Nonempty (HolomorphicRealisation f A) ↔
      ∃ m m' : MarkedStructure S, IsMarkedPullback f m m' ∧ MarkedStructure.Equiv A m' m := by
  constructor
  · rintro ⟨R⟩
    let m : MarkedStructure S := ⟨R.carrier, R.markTarget, R.markTarget_qc⟩
    let m' : MarkedStructure S := ⟨R.carrier, R.markSource, R.markSource_qc⟩
    refine ⟨m, m', ⟨R.holomorphic, R.conformal⟩, Diffeomorph.refl 𝓘(ℂ) R.carrier ω, ?_⟩
    exact R.isotopic.congr fun x => rfl
  · rintro ⟨m, m', ⟨hhol, hconf⟩, c, hc⟩
    obtain ⟨Kφ, hφ⟩ := m.isQuasiconformal
    refine ⟨HolomorphicRealisation.mk (carrier := m'.carrier)
      (m.marking.trans c.symm.toHomeomorph) m'.marking
      ⟨Kφ, hφ.trans_diffeomorph c.symm (by simp)⟩ m'.isQuasiconformal ?_ ?_ hconf⟩
    · exact hc.congr fun x => by simp
    · -- `c⁻¹ ∘ (φ ∘ f ∘ ψ⁻¹)` is holomorphic
      have hcs : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c.symm := c.symm.mdifferentiable (by simp)
      intro y hy
      exact ((hcs _).comp_mdifferentiableWithinAt y (hhol y hy))

end Thurston
