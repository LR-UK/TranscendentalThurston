module

public import Thurston.Foliation.MarkedRayNormBounds

@[expose] public section

/-! # Elapsed-time distance and positivity for the chosen marked pullbacks -/

open Set Function Filter SurfaceDynamics LiZhongQC
open scoped Manifold ContDiff ENNReal

namespace Thurston.TeichM

universe u
variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S} {g : ℕ}

/-- The genuine marked pullbacks inherit the elapsed-time distance
bound from the geodesic and nonexpansion, and the fixed foliation has
positive norm at every depth at time zero. -/
theorem dist_and_pos_norm_of_actual_ray_representatives
    (hg : HasGenus S g) (hex : ¬ IsExceptionalType g A.card 0)
    {f : LocalMap S} (h : PullbackHyp (A : Set S) f)
    (hσ : LipschitzWith 1 (pullbackM hg hex h))
    {Q : Type*} [TopologicalSpace Q] {o : TeichM S A hg hex}
    (F : FoliationData (TeichM S A hg hex) (FiniteMF o) Q o) (v : Q)
    (hN : ∀ x L, F.N x L = foliationNorm hg hex x L)
    (m : ℝ → MarkedStructure S)
    (hm : ∀ t ≥ 0, Quotient.mk (MarkedStructure.setoid S (A : Set S)) (m t) = F.ray v t) :
    (∀ k s t, 0 ≤ s → s ≤ t →
      MarkedStructure.teichDist (A : Set S) (h.pb^[k] (m s)) (h.pb^[k] (m t)) ≤ t - s) ∧
    ∀ k, 0 < normSq (h.pb^[k] (m 0)) (F.vert v).1 := by
  let P (k : ℕ) (t : ℝ) : TeichM S A hg hex :=
    Quotient.mk (MarkedStructure.setoid S (A : Set S)) (h.pb^[k] (m t))
  have hP (k : ℕ) (t : ℝ) (ht : 0 ≤ t) :
      (pullbackM hg hex h)^[k] (F.ray v t) = P k t := by
    induction k with
    | zero => exact (hm t ht).symm
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      change (Quotient.mk (MarkedStructure.setoid S (A : Set S)) (h.pb (h.pb^[k] (m t))) :
        TeichM S A hg hex) = _
      simp only [P, Function.iterate_succ_apply']
  refine ⟨?_, ?_⟩
  · intro k s t hs hst
    have ht := hs.trans hst
    have hd := (hσ.iterate k).dist_le_mul (F.ray v s) (F.ray v t)
    rw [hP k s hs, hP k t ht, F.geod v s t hs ht, abs_of_nonpos (sub_nonpos.2 hst)] at hd
    change dist (P k s) (P k t) ≤ _
    simpa only [one_pow, NNReal.coe_one, one_mul, neg_sub] using hd
  · intro k
    let L := F.vert v
    have hBase : foliationNorm hg hex (P 0 0) L = 1 := by
      change foliationNorm hg hex (Quotient.mk _ (m 0)) L = 1
      rw [hm 0 le_rfl, ← hN]
      simpa only [L, neg_zero, Real.exp_zero] using F.vert_ray v 0 le_rfl
    have hPos : 0 < normSq (m 0) L.1 := by
      by_contra! hzero
      have h := nonpos_iff_eq_zero.1 hzero
      change Real.sqrt ((normSq (m 0) L.1).toReal) = 1 at hBase
      rw [h, ENNReal.toReal_zero, Real.sqrt_zero] at hBase
      exact zero_ne_one hBase
    by_contra! hz
    have he := nonpos_iff_eq_zero.1 hz
    have hCompare := normSq_le_exp_teichDist (m 0) (h.pb^[k] (m 0)) L.1
    change normSq (h.pb^[k] (m 0)) L.1 = 0 at he
    rw [he, mul_zero] at hCompare
    exact hPos.not_ge hCompare

end Thurston.TeichM
