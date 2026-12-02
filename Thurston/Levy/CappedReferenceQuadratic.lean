module

public import Thurston.Levy.QuadraticDivisor
public import LiZhongQC.Lemmas.HurwitzProofChain

@[expose] public section

/-! # A reference quadratic differential on a capped analytic surface -/

open LiZhongQC
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

/-- Squaring an actual canonical differential gives a meromorphic
quadratic differential of divisor degree \(4g-4\). Here \(g\) is
the analytic genus, so the construction applies to a newly capped surface. -/
theorem exists_capped_reference_quadratic
    {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [CompactSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] :
    ∃ (q : X → ℂ → ℂ) (D : Divisor X), IsDiffFamily 2 0 q ∧
      (∀ x, MeromorphicAt (q x) (chartAt ℂ x x)) ∧
      (∀ x, (D x : WithTop ℤ) = meromorphicOrderAt (q x) (chartAt ℂ x x)) ∧
      D.deg = 4 * (genus X : ℤ) - 4 := by
  obtain ⟨K, hK, hDegree⟩ := h77d_exists_canonical_degree_analytic (S := X)
  obtain ⟨ω₀, hω, hMer, hOrd⟩ := hK
  let q (x : X) (z : ℂ) := (ω₀ x z) ^ 2
  have hq : IsDiffFamily 2 0 q := by
    refine ⟨fun x z hz => ?_, fun x y z hz hx => ?_⟩
    · simp [q, hω.1 x z hz]
    · have h := hω.2 x y z hz hx
      simp only [zpow_ofNat, pow_one, pow_zero, mul_one] at h ⊢
      change (ω₀ y z) ^ 2 = (ω₀ x (chartTransition x y z)) ^ 2 *
        (deriv (chartTransition x y) z) ^ 2
      rw [h, mul_pow]
  refine ⟨q, K + K, hq, fun x => (hMer x).pow 2, ?_, ?_⟩
  · intro x
    rw [Finsupp.add_apply]
    change ((K x + K x : ℤ) : WithTop ℤ) =
      meromorphicOrderAt ((ω₀ x) ^ 2) (chartAt ℂ x x)
    rw [meromorphicOrderAt_pow (hMer x), ← hOrd x]
    change ((K x + K x : ℤ) : WithTop ℤ) = ((2 : ℤ) : WithTop ℤ) * (K x : WithTop ℤ)
    exact_mod_cast (show K x + K x = 2 * K x by ring)
  · rw [← k22rr_degree_eq (K + K), map_add, k22rr_degree_eq, hDegree]
    ring

end Thurston
