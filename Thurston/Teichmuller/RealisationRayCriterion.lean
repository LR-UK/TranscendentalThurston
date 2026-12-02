module

public import Thurston.Teichmuller.RayDichotomy

@[expose] public section

/-! # Holomorphic realisations and the generalised obstruction alternative -/

open Set SurfaceDynamics LiZhongQC
open scoped Manifold ContDiff

noncomputable section

namespace Thurston.TeichM

universe u

variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S} {g : ℕ}

/-- With the measured-foliation input on the actual marked space, the realisation
criterion is equivalent to the absence of a generalised ray obstruction.
The conversion between ordinary and generalised obstructions can therefore
be supplied independently of the fixed-point argument. -/
theorem nonempty_holomorphicRealisation_iff_no_generalised_obstruction
    (hg : HasGenus S g) (hex : ¬ IsExceptionalType g A.card 0)
    {f : LocalMap S} (h : PullbackHyp (A : Set S) f) {x₀ y : S} (hy : y ∉ (A : Set S))
    (hinf : {x | x ∈ connectedComponentIn (regDomain f (A : Set S)) x₀ ∧
      f.totalize x = y}.Infinite)
    {M Q : Type*} [TopologicalSpace M] [FirstCountableTopology M] [TopologicalSpace Q]
    [CompactSpace Q] [FirstCountableTopology Q] {o : TeichM S A hg hex}
    (F : FoliationData (TeichM S A hg hex) M Q o) :
    Nonempty (HolomorphicRealisation f (A : Set S)) ↔
      ¬ ∃ q B, 0 ≤ B ∧ F.IsObstruction (pullbackM hg hex h) q B := by
  have dichotomy := ray_dichotomy hg hex h hy hinf F
  constructor
  · intro hR
    obtain ⟨p, hp⟩ := (Teich.exists_fixed_iff h).2 hR
    have hstrict : StrictlyDecreasesDist (pullbackM hg hex h) := by
      haveI : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
      have hAc : IsClosed (A : Set S) := A.finite_toSet.isClosed
      have hV : IsOpen (regDomain f (A : Set S)) := isOpen_regDomain h.continuous hAc
      exact strictlyDecreasesDist_pullback hg hex h hV.connectedComponentIn
        isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
        (hasInfiniteSheets_of_infinite_fibre f h.continuous hAc h.singularValues hy hinf)
    rintro ⟨q, B, -, hob⟩
    exact F.not_fixed_and_obstruction (hstrict.tendsto_iterate_of_fixed hp) hob
  · intro hno
    rcases dichotomy with ⟨⟨p, hp, -, -⟩, _⟩ | ⟨hob, _⟩
    · exact (Teich.exists_fixed_iff h).1 ⟨p, hp⟩
    · exact (hno hob).elim

end Thurston.TeichM
