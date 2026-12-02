module

public import Thurston.Teichmuller.ExactMarkedTeichmullerRay
public import LiZhongQC.Lemmas.FiniteTypeComparison

@[expose] public section

open Set Function Topology LiZhongQC
open scoped Manifold ContDiff ENNReal

namespace Thurston

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]

/-- The positive finite-type distance is attained by a marked
Teichmüller map whose initial differential has unit area. -/
theorem exists_unitArea_teichmullerComparison {g n m : ℕ}
    (hex : ¬ IsExceptionalType g n m) (Y X : MarkedFiniteTypeRS S g n m)
    (ht : 0 < teichDistanceFT (Quot.mk _ Y) (Quot.mk _ X)) :
    let t := teichDistanceFT (Quot.mk _ Y) (Quot.mk _ X)
    ∃ (f : Y.X.carrier ≃ₜ X.X.carrier) (q : Y.X.carrier → ℂ → ℂ) (r : X.X.carrier → ℂ → ℂ),
      ((Y.marking.trans f : S ≃ₜ X.X.carrier) : C(S, X.X.carrier)).Homotopic X.marking ∧
      IsTeichmullerMap f q r (teichRayParameter t) ∧ quadDiffNorm q = 1 := by
  let t := teichDistanceFT (Quot.mk _ Y) (Quot.mk _ X)
  let a := Y.marking.symm.trans X.marking
  letI : Nonempty Y.X.carrier := ConnectedSpace.toNonempty
  have hA : IsQCRS a := s28q_isQCRS_trans (s28q_isQCRS_symm Y.qc) X.qc
  obtain ⟨f, hf, hfa, hmin, hcase⟩ :=
    s82cmp_extremal_comparison hex Y.X.structure' X.X a hA
  have hMark : ((Y.marking.trans f : S ≃ₜ X.X.carrier) : C(S, X.X.carrier)).Homotopic X.marking := by
    have hp := hfa.comp (ContinuousMap.Homotopic.refl (Y.marking : C(S, Y.X.carrier)))
    have ha : (a : C(Y.X.carrier, X.X.carrier)).comp (Y.marking : C(S, Y.X.carrier)) = (X.marking : C(S, X.X.carrier)) := by
      ext x
      change X.marking (Y.marking.symm (Y.marking x)) = X.marking x
      rw [Y.marking.symm_apply_apply]
    rw [ha] at hp
    exact hp
  obtain ⟨f', hf', hmark', hDist, hmin'⟩ := ft_attained hex Y X
  have hMax : maxDilatationRS f = maxDilatationRS f' := le_antisymm
    (hmin f' hf' ((ft_homotopic_of_marking hMark).symm.trans (ft_homotopic_of_marking hmark')))
    (hmin' f hf hMark)
  have hDist' : t = (1 / 2) * Real.log (maxDilatationRS f).toReal := by
    rw [hMax]
    exact hDist
  rcases hcase with hConf | ⟨q, r, k, hk, hT, hUnit, -⟩
  · have h₁ : IsKQCRS f 1 := (isKQCRS_one_iff f).2 hConf
    have hEq : maxDilatationRS f = 1 :=
      le_antisymm (by simpa using maxDilatationRS_le h₁) (s29_m_one_le_maxDilatationRS hf)
    have hz : t = 0 := by simpa only [hEq, ENNReal.toReal_one, Real.log_one, mul_zero] using hDist'
    exact False.elim (ht.ne' hz)
  · have hK : 0 < (1 + k) / (1 - k) := div_pos (by linarith) (sub_pos.mpr hT.2.k_lt_one)
    rw [(teichmullerMap_beltrami hT.2).2, ENNReal.toReal_ofReal hK.le] at hDist'
    have hLog : 2 * t = Real.log ((1 + k) / (1 - k)) := by linarith
    have hEq : (1 + k) / (1 - k) = Real.exp (2 * t) := by rw [hLog, Real.exp_log hK]
    have hRay := stretch_teichRayParameter ht.le
    have hK' := (div_eq_iff (sub_ne_zero.mpr hT.2.k_lt_one.ne')).mp hEq
    have hRay' := (div_eq_iff (sub_ne_zero.mpr (teichRayParameter_lt_one t).ne')).mp hRay
    have hParam : k = teichRayParameter t := by
      nlinarith [mul_pos (add_pos_of_pos_of_nonneg (Real.exp_pos (2 * t)) zero_le_one)
        (show 0 < (1 : ℝ) from zero_lt_one)]
    exact ⟨f, q, r, hMark, hParam ▸ hT.2, hUnit⟩

end Thurston

