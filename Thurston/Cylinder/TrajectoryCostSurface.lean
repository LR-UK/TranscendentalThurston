module

public import Thurston.Cylinder.TrajectorySpeed
public import TauCeti.Geometry.Manifold.Riemannian.EVariationComparison

@[expose] public section

/-! # The cost of a trajectory piece (Q0002 step L5(e))

On a Riemann surface `M` whose metric is the path metric of a Riemannian metric `g`
(`IsRiemannianManifold`), let `c₀ · ds₀ ≤ ‖·‖_g` (`bg_comparison`). Suppose the chosen weight is at
least `F = λ |q|^{1/2} / σ` along a unit-speed trajectory `γ` on `[a, b]`. Then the weighted
variation of `γ` there is at least `(λ c₀ / 4)(b - a)`.

**Proof.** Apply `wVarOn_ge_of_lower` with `G = ‖γ'‖_g`.
* The variation bound is Tau Ceti `pathELength_le_eVariationOn`; `pathELength` is
  definitionally `∫ ‖γ'‖_g`.
* The coupled bound `F · G ≥ λ c₀` uses `mfderiv_traj_apply_one` (velocity `v` with
  `q v² = 1`) and `c₀ σ |v| ≤ ‖γ'‖_g`, which give `F · G ≥ λ c₀ |q|^{1/2} |v| = λ c₀`.

For the dyadic density, `λ = 2^{-j}/C` on `W_j`. The cost over `[2^j, 2^{j+1}]` is then at least
`c₀/(4C)`, for every trajectory.
-/

open Set Filter Topology MeasureTheory LiZhongQC Bundle
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

variable {M : Type*} [MetricSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ω M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, ℂ) x)] [IsManifold 𝓘(ℝ, ℂ) 1 M]
  [IsContinuousRiemannianBundle ℂ (fun x : M => TangentSpace 𝓘(ℝ, ℂ) x)]
  [IsRiemannianManifold 𝓘(ℝ, ℂ) M]

omit [IsManifold 𝓘(ℂ) ω M] in
/-- **The cost of a trajectory piece.** -/
theorem traj_wVarOn_ge {ψ : PartitionOfUnity M M} {c₀ : ℝ}
    (hcomp : ∀ (y : M) (v : TangentSpace 𝓘(ℝ, ℂ) y),
      c₀ * (bgCoeff ψ y (chartAt ℂ y y) * ‖@id ℂ v‖) ≤ ‖v‖)
    (hσ : ∀ y : M, 0 ≤ bgCoeff ψ y (chartAt ℂ y y))
    {q : M → ℂ → ℂ} {w : M → ℝ≥0∞} {lam : ℝ} {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hγ : ∀ t ∈ Icc a b, s26v_IsTrajAt q γ t)
    (hFc : ContinuousOn (fun t => lam * Real.sqrt ‖q (γ t) (chartAt ℂ (γ t) (γ t))‖ /
      bgCoeff ψ (γ t) (chartAt ℂ (γ t) (γ t))) (Icc a b))
    (hFpos : ∀ t ∈ Icc a b, 0 < lam * Real.sqrt ‖q (γ t) (chartAt ℂ (γ t) (γ t))‖ /
      bgCoeff ψ (γ t) (chartAt ℂ (γ t) (γ t)))
    (hw : ∀ t ∈ Icc a b, ENNReal.ofReal (lam * Real.sqrt ‖q (γ t) (chartAt ℂ (γ t) (γ t))‖ /
      bgCoeff ψ (γ t) (chartAt ℂ (γ t) (γ t))) ≤ w (γ t)) :
    ENNReal.ofReal (lam * c₀) / 4 * ENNReal.ofReal (b - a) ≤ wVarOn w γ (Icc a b) := by
  refine wVarOn_ge_of_lower w γ hab hFc hFpos
    (G := fun r => ‖mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) γ r 1‖ₑ) ?_ hw ?_
  · intro s t has hst htb
    have hmd : MDifferentiableOn 𝓘(ℝ) 𝓘(ℝ, ℂ) γ (Icc s t) := fun r hr =>
      (mdifferentiableAt_traj (hγ r ⟨has.trans hr.1, hr.2.trans htb⟩)).mdifferentiableWithinAt
    rw [← Manifold.pathELength_eq_lintegral_mfderiv_Icc]
    exact TauCeti.Manifold.pathELength_le_eVariationOn hmd
  · intro r hr
    obtain ⟨v, hqv, hvv⟩ := mfderiv_traj_apply_one (hγ r hr)
    set σ := bgCoeff ψ (γ r) (chartAt ℂ (γ r) (γ r)) with hσdef
    set Q := ‖q (γ r) (chartAt ℂ (γ r) (γ r))‖ with hQ
    have hFr := hFpos r hr
    have hσpos : 0 < σ := by
      rcases (hσ (γ r)).lt_or_eq with h | h
      · exact h
      · exfalso
        have h0 : bgCoeff ψ (γ r) (chartAt ℂ (γ r) (γ r)) = 0 := h.symm
        rw [h0, div_zero] at hFr
        exact lt_irrefl 0 hFr
    have hunit : Real.sqrt Q * ‖v‖ = 1 := by
      have h := congrArg norm hqv
      rw [norm_mul, norm_pow, norm_one] at h
      rw [← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_mul (norm_nonneg _), h, Real.sqrt_one]
    have hlam : 0 < lam := by
      have hQ0 : 0 < Real.sqrt Q := by
        rcases (Real.sqrt_nonneg Q).lt_or_eq with h | h
        · exact h
        · rw [← h] at hunit; simp at hunit
      by_contra hneg
      push Not at hneg
      have : lam * Real.sqrt Q / σ ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hneg hQ0.le) hσpos.le
      linarith
    have hG : ENNReal.ofReal (c₀ * (σ * ‖v‖)) ≤ ‖mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) γ r 1‖ₑ := by
      rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      have := hcomp (γ r) (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) γ r 1)
      rwa [hvv] at this
    calc ENNReal.ofReal (lam * c₀)
        = ENNReal.ofReal (lam * Real.sqrt Q / σ) * ENNReal.ofReal (c₀ * (σ * ‖v‖)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
          linear_combination (-c₀) * hunit
      _ ≤ ENNReal.ofReal (lam * Real.sqrt Q / σ) * ‖mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) γ r 1‖ₑ := by gcongr

/-- **The cost of a trajectory piece**, with the continuity of `|q|^{1/2}/σ` discharged
(`continuousAt_qRatio`). -/
theorem traj_wVarOn_ge' {ψ : PartitionOfUnity M M}
    (hψ : ψ.IsSubordinate fun i => (chartAt ℂ i).source) {c₀ : ℝ}
    (hcomp : ∀ (y : M) (v : TangentSpace 𝓘(ℝ, ℂ) y),
      c₀ * (bgCoeff ψ y (chartAt ℂ y y) * ‖@id ℂ v‖) ≤ ‖v‖)
    {q : M → ℂ → ℂ} (hq : IsHolQuadDiff q) {w : M → ℝ≥0∞} {lam : ℝ} {γ : ℝ → M} {a b : ℝ}
    (hab : a ≤ b) (hγ : ∀ t ∈ Icc a b, s26v_IsTrajAt q γ t)
    (hFpos : ∀ t ∈ Icc a b, 0 < lam * qRatio ψ q (γ t))
    (hw : ∀ t ∈ Icc a b, ENNReal.ofReal (lam * qRatio ψ q (γ t)) ≤ w (γ t)) :
    ENNReal.ofReal (lam * c₀) / 4 * ENNReal.ofReal (b - a) ≤ wVarOn w γ (Icc a b) := by
  have e : ∀ t, lam * Real.sqrt ‖q (γ t) (chartAt ℂ (γ t) (γ t))‖ /
      bgCoeff ψ (γ t) (chartAt ℂ (γ t) (γ t)) = lam * qRatio ψ q (γ t) := fun t => by
    rw [qRatio, mul_div_assoc]
  refine traj_wVarOn_ge hcomp (fun y => (bgCoeff_pos hψ y
    ((chartAt ℂ y).map_source (mem_chart_source ℂ y))).le) hab hγ ?_
    (fun t ht => by rw [e]; exact hFpos t ht) (fun t ht => by rw [e]; exact hw t ht)
  simp_rw [e]
  intro t ht
  exact (continuousAt_const.mul ((continuousAt_qRatio hψ hq (γ t)).comp
    (hγ t ht).1)).continuousWithinAt


/-- **The cost of a trajectory piece, localised** (ANSWER Q0010): global holomorphy replaced by
continuity of `|q|^{1/2}/σ` along the segment (for the lifted differential on the regular locus,
`continuousAt_qRatio_liftQD`). -/
theorem traj_wVarOn_ge_of_cont {ψ : PartitionOfUnity M M}
    (hψ : ψ.IsSubordinate fun i => (chartAt ℂ i).source) {c₀ : ℝ}
    (hcomp : ∀ (y : M) (v : TangentSpace 𝓘(ℝ, ℂ) y),
      c₀ * (bgCoeff ψ y (chartAt ℂ y y) * ‖@id ℂ v‖) ≤ ‖v‖)
    {q : M → ℂ → ℂ} {w : M → ℝ≥0∞} {lam : ℝ} {γ : ℝ → M} {a b : ℝ}
    (hab : a ≤ b) (hγ : ∀ t ∈ Icc a b, s26v_IsTrajAt q γ t)
    (hqc : ∀ t ∈ Icc a b, ContinuousAt (qRatio ψ q) (γ t))
    (hFpos : ∀ t ∈ Icc a b, 0 < lam * qRatio ψ q (γ t))
    (hw : ∀ t ∈ Icc a b, ENNReal.ofReal (lam * qRatio ψ q (γ t)) ≤ w (γ t)) :
    ENNReal.ofReal (lam * c₀) / 4 * ENNReal.ofReal (b - a) ≤ wVarOn w γ (Icc a b) := by
  have e : ∀ t, lam * Real.sqrt ‖q (γ t) (chartAt ℂ (γ t) (γ t))‖ /
      bgCoeff ψ (γ t) (chartAt ℂ (γ t) (γ t)) = lam * qRatio ψ q (γ t) := fun t => by
    rw [qRatio, mul_div_assoc]
  refine traj_wVarOn_ge hcomp (fun y => (bgCoeff_pos hψ y
    ((chartAt ℂ y).map_source (mem_chart_source ℂ y))).le) hab hγ ?_
    (fun t ht => by rw [e]; exact hFpos t ht) (fun t ht => by rw [e]; exact hw t ht)
  simp_rw [e]
  intro t ht
  exact (continuousAt_const.mul ((hqc t ht).comp (hγ t ht).1)).continuousWithinAt
end Thurston
