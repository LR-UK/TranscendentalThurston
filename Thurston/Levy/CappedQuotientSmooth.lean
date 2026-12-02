module

public import Thurston.Levy.AnalyticRoundCoordinate
public import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
public import Thurston.Levy.MeromorphicQuadraticQuotient
public import Thurston.Levy.MeromorphicCoordinateWinding

@[expose] public section

/-! # The normalized quotient on the capped core -/

open Set Filter Function Metric Topology Jacobians TauCeti
open scoped Manifold ContDiff TauCeti.ComplexManifold

noncomputable section

namespace Thurston

variable {V X : Type*}
  [TopologicalSpace V] [T2Space V] [ChartedSpace ℂ V] [IsManifold 𝓘(ℂ) ω V]
  [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

/-- The normalized quotient is real-smooth and nonzero wherever the
orders of both constituent differentials vanish in the embedded core. -/
theorem normalized_core_quotient_contMDiffAt
    {G : V → X} {g : X → V}
    (hE : IsOpenEmbedding G)
    (hgHol : ∀ x ∈ range G, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g x)
    (Q : MeromorphicFunction V) (D E : V →₀ ℤ)
    (hOrder : ∀ v, Q.orderW v = ((D v - E v : ℤ) : WithTop ℤ))
    {x : X} (hx : x ∈ range G) (hD : D (g x) = 0) (hE₀ : E (g x) = 0) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (Q.holoRepr ∘ g) x ∧ Q.holoRepr (g x) ≠ 0 := by
  have hQ₀ : Q.orderW (g x) = 0 := by simp [hOrder, hD, hE₀]
  have hQ := meromorphicFunction_holoRepr_regular_of_orderW_zero Q (g x) hQ₀
  refine ⟨?_, hQ.2⟩
  have hO : (range G : Set X) ∈ 𝓝 x := hE.isOpen_range.mem_nhds hx
  have hD' : {v | D v = 0} ∈ 𝓝 (g x) :=
    (show IsOpen {v | D v = 0} by
      convert D.support.finite_toSet.isClosed.isOpen_compl using 1
      ext v
      simp [Finsupp.mem_support_iff]).mem_nhds hD
  have hE' : {v | E v = 0} ∈ 𝓝 (g x) :=
    (show IsOpen {v | E v = 0} by
      convert E.support.finite_toSet.isClosed.isOpen_compl using 1
      ext v
      simp [Finsupp.mem_support_iff]).mem_nhds hE₀
  have hAnalytic : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (Q.holoRepr ∘ g) x := by
    rw [contMDiffAt_iff_eventually_mdifferentiableAt (by simp)]
    have hC := (hgHol x hx).continuousAt
    filter_upwards [hO, hC.preimage_mem_nhds hD', hC.preimage_mem_nhds hE'] with y hy hDy hEy
    have hQy : Q.orderW (g y) = 0 := by
      rw [hOrder, (show D (g y) = 0 from hDy), (show E (g y) = 0 from hEy)]
      simp
    exact (meromorphicFunction_holoRepr_regular_of_orderW_zero Q (g y) hQy).1.comp y (hgHol y hy)
  have hSmooth : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (Q.holoRepr ∘ g) x := hAnalytic.of_le le_top
  simpa using hSmooth.restrictScalars ℝ

end Thurston
