module

public import Thurston.Foliation.TeichNorm
public import Thurston.Teichmuller.RayDichotomy

@[expose] public section

/-! # The norm estimate of a ray obstruction on actual marked pullbacks -/

open Set Function Filter SurfaceDynamics LiZhongQC
open scoped Manifold ContDiff ENNReal

namespace Thurston.TeichM

universe u
variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S} {g : ℕ}

/-- The ray obstruction inequality bounds the squared marked norm on
each chosen pullback of an actual representative of the ray. Its bound
is positive and finite. -/
theorem normSq_pullback_iterate_le_of_marked_ray_obstruction
    (hg : HasGenus S g) (hex : ¬ IsExceptionalType g A.card 0)
    {f : LocalMap S} (h : PullbackHyp (A : Set S) f)
    {Q : Type*} [TopologicalSpace Q] {o : TeichM S A hg hex}
    (F : FoliationData (TeichM S A hg hex) (FiniteMF o) Q o) (v : Q) {B : ℝ}
    (hOb : F.IsObstruction (pullbackM hg hex h) v B)
    (hN : ∀ x L, F.N x L = foliationNorm hg hex x L)
    (m : ℝ → MarkedStructure S)
    (hm : ∀ t ≥ 0, Quotient.mk (MarkedStructure.setoid S (A : Set S)) (m t) = F.ray v t) :
    (ENNReal.ofReal B ^ 2 ≠ 0) ∧ ENNReal.ofReal B ^ 2 ≠ ⊤ ∧
      ∀ k t, 0 ≤ t → normSq (h.pb^[k] (m t)) (F.vert v).1 ≤
        ENNReal.ofReal B ^ 2 * ENNReal.ofReal (Real.exp (-(2 * t))) := by
  have hB : 1 ≤ B := by
    have h := hOb 0 le_rfl 0
    simpa only [Function.iterate_zero_apply, F.vert_ray v 0 le_rfl, neg_zero, Real.exp_zero, mul_one] using h
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hBN : ENNReal.ofReal B ≠ 0 := (ENNReal.ofReal_pos.2 hB₀).ne'
  refine ⟨pow_ne_zero _ hBN, ENNReal.pow_ne_top ENNReal.ofReal_ne_top, fun k t ht => ?_⟩
  let P (j : ℕ) : MarkedStructure S := h.pb^[j] (m t)
  have hIter (j : ℕ) : (pullbackM hg hex h)^[j] (F.ray v t) =
      Quotient.mk (MarkedStructure.setoid S (A : Set S)) (P j) := by
    induction j with
    | zero => exact (hm t ht).symm
    | succ j ih =>
        rw [Function.iterate_succ_apply', ih]
        change (Quotient.mk (MarkedStructure.setoid S (A : Set S)) (h.pb (P j)) :
          TeichM S A hg hex) = _
        simp only [P, Function.iterate_succ_apply']
  let x := (Quotient.mk (MarkedStructure.setoid S (A : Set S)) (P k) : TeichM S A hg hex)
  let L := F.vert v
  have hX : (pullbackM hg hex h)^[k] (F.ray v t) = x := hIter k
  have hf₀ : F.N x L ≤ B * Real.exp (-t) := hX ▸ hOb t ht k
  have hf : foliationNorm hg hex x L ≤ B * Real.exp (-t) := (hN x L) ▸ hf₀
  have hv : ENNReal.ofReal (foliationNorm hg hex x L) ^ 2 = normSq (P k) L.1 := by
    rw [← ENNReal.ofReal_pow (foliationNorm_nonneg hg hex x L)]
    change ENNReal.ofReal ((Real.sqrt (teichNormSq x L.1).toReal) ^ 2) = _
    rw [
      Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (teichNormSq_ne_top hg hex L x)]
    rfl
  have hs : ENNReal.ofReal ((B * Real.exp (-t)) ^ 2) =
      ENNReal.ofReal B ^ 2 * ENNReal.ofReal (Real.exp (-(2 * t))) := by
    rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg B), ENNReal.ofReal_pow hB₀.le,
      pow_two (Real.exp (-t)), ← Real.exp_add]
    congr 3
    ring
  rw [← hv, ← hs]
  exact (ENNReal.ofReal_pow (foliationNorm_nonneg hg hex x L) 2).symm.le.trans
    (ENNReal.ofReal_le_ofReal ((sq_le_sq₀ (foliationNorm_nonneg hg hex x L)
      (mul_nonneg hB₀.le (Real.exp_pos _).le)).2 hf))

end Thurston.TeichM
