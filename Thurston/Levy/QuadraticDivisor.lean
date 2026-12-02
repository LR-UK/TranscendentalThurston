module

public import LiZhongQC.Ch07.S25_QuadraticDifferentials
public import Jacobians.H1Genus.CechH1CupKill
public import Jacobians.ProperDegree.LinearSystemDegree

@[expose] public section

/-! # The total divisor order of a meromorphic quadratic differential -/

open Set Filter Topology LiZhongQC
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace Thurston

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

/-- Dividing a quadratic differential by the square of a one-form gives a
scalar function. The chart weights cancel, including at zeros when both
sides use the same total division convention. -/
theorem eventuallyEq_quadratic_quotient_local
    {q ω₀ : X → ℂ → ℂ} (hq : IsDiffFamily 2 0 q) (hω : IsDiffFamily 1 0 ω₀) (x : X) :
    let f (y : X) := q y (chartAt ℂ y y) / ω₀ y (chartAt ℂ y y) ^ 2
    f ∘ (chartAt ℂ x).symm =ᶠ[𝓝 (chartAt ℂ x x)]
      fun z => q x z / ω₀ x z ^ 2 := by
  intro f
  filter_upwards [(chartAt ℂ x).open_target.mem_nhds
    ((chartAt ℂ x).map_source (mem_chart_source ℂ x))] with z hz
  let y := (chartAt ℂ x).symm z
  let d := deriv (chartTransition y x) z
  have hy : y ∈ (chartAt ℂ y).source := mem_chart_source ℂ y
  have hd : d ≠ 0 := (s23_transition y x hz hy).2
  have hqz := hq.2 y x z hz hy
  have hωz := hω.2 y x z hz hy
  simp only [zpow_ofNat, pow_zero, pow_one, mul_one] at hqz hωz
  change q x z = q y (chartAt ℂ y y) * d ^ 2 at hqz
  change ω₀ x z = ω₀ y (chartAt ℂ y y) * d at hωz
  change q y (chartAt ℂ y y) / ω₀ y (chartAt ℂ y y) ^ 2 = q x z / ω₀ x z ^ 2
  rw [hqz, hωz, mul_pow]
  by_cases hw : ω₀ y (chartAt ℂ y y) = 0
  · simp [hw]
  · field_simp [hw, hd]

/-- The divisor of a meromorphic quadratic differential of finite local
order has degree four times the genus minus four. Its finite support
follows by adding the principal divisor of its quotient by a canonical
one-form squared to twice the canonical divisor. -/
theorem exists_quadDivisor_degree {g : ℕ} [T2Space X] [ConnectedSpace X]
    (hX : HasGenus X g) {q : X → ℂ → ℂ} (hq : IsDiffFamily 2 0 q)
    (hqm : ∀ x, MeromorphicAt (q x) (chartAt ℂ x x))
    (hqfin : ∀ x, meromorphicOrderAt (q x) (chartAt ℂ x x) ≠ ⊤) :
    ∃ Q : LiZhongQC.Divisor X,
      Q.deg = 4 * (g : ℤ) - 4 ∧
      ∀ x, (Q x : WithTop ℤ) = meromorphicOrderAt (q x) (chartAt ℂ x x) := by
  letI : CompactSpace X := hX.1
  obtain ⟨K, hK⟩ := k22q_canonical_exists (S := X)
  have hKd := deg_canonical hX hK
  obtain ⟨ω₀, hω, hωm, hωo⟩ := hK
  let f (y : X) := q y (chartAt ℂ y y) / ω₀ y (chartAt ℂ y y) ^ 2
  have he (x : X) : f ∘ (chartAt ℂ x).symm =ᶠ[𝓝 (chartAt ℂ x x)]
      fun z => q x z / ω₀ x z ^ 2 :=
    eventuallyEq_quadratic_quotient_local hq hω x
  let F : Jacobians.MeromorphicFunction X :=
    ⟨f, fun x => ((hqm x).div ((hωm x).pow 2)).congr
      ((he x).symm.filter_mono nhdsWithin_le_nhds)⟩
  have hOrd (x : X) : F.orderW x =
      meromorphicOrderAt (q x) (chartAt ℂ x x) - 2 * (K x : WithTop ℤ) := by
    change meromorphicOrderAt (f ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) = _
    rw [meromorphicOrderAt_congr ((he x).filter_mono nhdsWithin_le_nhds)]
    change meromorphicOrderAt (q x / (ω₀ x) ^ 2) (chartAt ℂ x x) = _
    rw [meromorphicOrderAt_div (hqm x) ((hωm x).pow 2),
      meromorphicOrderAt_pow (hωm x), ← hωo x]
    norm_num
  have hFo (x : X) : F.orderW x ≠ ⊤ := by
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp (hqfin x)
    rw [hOrd x, ← hm, ← WithTop.coe_ofNat 2]
    push_cast
    exact WithTop.coe_ne_top
  let Q : LiZhongQC.Divisor X := Jacobians.MeromorphicFunction.div X F + K + K
  refine ⟨Q, ?_, ?_⟩
  · rw [← k22rr_degree_eq Q]
    change Jacobians.Divisor.deg X (Jacobians.MeromorphicFunction.div X F + K + K) = _
    rw [map_add, map_add, Jacobians.MeromorphicFunction.deg_div, k22rr_degree_eq, hKd, zero_add]
    ring
  · intro x
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp (hqfin x)
    have h := hOrd x
    rw [Jacobians.MeromorphicFunction.orderW_eq_div hFo, ← hm] at h
    rw [← WithTop.coe_ofNat 2] at h
    have hh : Jacobians.MeromorphicFunction.div X F x = m - 2 * K x := by exact_mod_cast h
    rw [← hm]
    change ((Jacobians.MeromorphicFunction.div X F + K + K) x : WithTop ℤ) = (m : WithTop ℤ)
    rw [Finsupp.add_apply, Finsupp.add_apply, hh]
    exact_mod_cast (show m - 2 * K x + K x + K x = m by ring)

end Thurston
