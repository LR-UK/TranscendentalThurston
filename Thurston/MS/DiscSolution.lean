module

public import Thurston.MS.DiscSolutionDonor

@[expose] public section

/-! # Disc-normalised Beltrami solutions: existence, distortion bound and uniqueness

For a Beltrami coefficient `μ` on the unit disc `Δ` with `‖μ‖ ≤ k < 1` a.e. there is a
disc-normalised solution `f` (`LiZhongQC.IsDiscNormalizedSolution f μ`: a q.c. self-map of `Δ` with
dilatation `μ` a.e., whose homeomorphic extension to `Δ̄` fixes `1, i, -1`); it is
`(1+k)/(1-k)`-q.c. on `Δ`, and any two such solutions agree on `Δ`.

*Existence.*  Pull `μ` back to the upper half-plane by the Möbius map `D = s27v_dmap : ℍ → Δ`
(`discPullCoeff`), so that its Cayley transport `s27v_discCoeff` is `μ` again on `Δ`
(`discCoeff_discPullCoeff`), and apply Li–Zhong's `s27v_fSym_disc` (copied in
`Thurston.MS.DiscSolutionDonor`): `D ∘ f^ν ∘ D⁻¹` is the disc-normalised solution.

*Distortion.*  Li–Zhong S13 `abQ_isKQC`.

*Uniqueness.*  Li–Zhong S13 `abT_seq` (Theorem 13.8, sequential form) for the family equal to the
first solution at `t = 0` and to the second one elsewhere, with constant coefficient.
-/

open Complex Set Metric Filter Topology MeasureTheory LiZhongQC
open scoped ComplexConjugate

noncomputable section

namespace Thurston.MS

open Thurston.MS.LZ

/-- The coefficient on `ℍ` whose Cayley transport `s27v_discCoeff` is `μ` on `Δ`:
`ν(z) = -μ(D z) · conj((1 + D z)²)/(1 + D z)²`, with `D = s27v_dmap`. -/
def discPullCoeff (μ : ℂ → ℂ) (z : ℂ) : ℂ :=
  -(μ (s27v_dmap z) * (conj ((1 + s27v_dmap z) ^ 2) / (1 + s27v_dmap z) ^ 2))

theorem one_add_ne_zero_of_mem_unitDisc {w : ℂ} (hw : w ∈ unitDisc) : (1 : ℂ) + w ≠ 0 := by
  intro h0
  have hn : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
  rw [show w = -1 by linear_combination h0, norm_neg, norm_one] at hn
  exact lt_irrefl _ hn

/-- The Cayley transport of `discPullCoeff μ` is `μ` on the disc. -/
theorem discCoeff_discPullCoeff (μ : ℂ → ℂ) {w : ℂ} (hw : w ∈ unitDisc) :
    s27v_discCoeff (discPullCoeff μ) w = μ w := by
  have hq : (1 + w) ^ 2 ≠ 0 := pow_ne_zero 2 (one_add_ne_zero_of_mem_unitDisc hw)
  have hq' : conj ((1 + w) ^ 2) ≠ 0 := (map_ne_zero _).2 hq
  rw [s27v_discCoeff, discPullCoeff, s27v_b_dmap_dinv hw, neg_mul, neg_neg, mul_assoc,
    div_mul_div_comm, mul_comm (conj ((1 + w) ^ 2)) ((1 + w) ^ 2),
    div_self (mul_ne_zero hq hq'), mul_one]

theorem measurable_s27v_dmap : Measurable s27v_dmap := by
  have h : s27v_dmap = fun z => -((z - I) / (z + I)) := funext fun z => by
    simp only [s27v_dmap, cayley]
  rw [h]
  exact ((measurable_id.sub_const I).div (measurable_id.add_const I)).neg

/-- `discPullCoeff μ` is a Beltrami coefficient on `ℍ` with the same bound. -/
theorem isBeltramiCoeff_discPullCoeff {μ : ℂ → ℂ} {k : ℝ}
    (hμ : IsBeltramiCoeff μ unitDisc k) : IsBeltramiCoeff (discPullCoeff μ) upperHalf k := by
  have hDK : IsKQC s27v_dmap upperHalf 1 :=
    isKQC_one_of_conformal isOpen_upperHalf s27v_b_dmap_conformal
  have hsub : s27v_dmap '' upperHalf ⊆ unitDisc := s27v_b_dmap_conformal.2.2.subset
  have hmemD : ∀ᵐ z ∂(volume.restrict upperHalf), s27v_dmap z ∈ unitDisc :=
    s23_c2_ae_pullback hDK hsub (ae_restrict_mem isOpen_ball.measurableSet)
  refine ⟨?_, ?_⟩
  · set g := hμ.1.mk μ
    have hg : Measurable g := hμ.1.stronglyMeasurable_mk.measurable
    have hae : ∀ᵐ z ∂(volume.restrict upperHalf), μ (s27v_dmap z) = g (s27v_dmap z) :=
      s23_c2_ae_pullback hDK hsub (P := fun u => μ u = g u) hμ.1.ae_eq_mk
    have hq : Measurable fun z => (1 + s27v_dmap z) ^ 2 :=
      (measurable_const.add measurable_s27v_dmap).pow_const 2
    have hc : Measurable fun z => conj ((1 + s27v_dmap z) ^ 2) :=
      Complex.continuous_conj.measurable.comp hq
    have hm : Measurable fun z =>
        -(g (s27v_dmap z) * (conj ((1 + s27v_dmap z) ^ 2) / (1 + s27v_dmap z) ^ 2)) :=
      ((hg.comp measurable_s27v_dmap).mul (hc.div hq)).neg
    refine hm.aestronglyMeasurable.congr ?_
    filter_upwards [hae] with z hz
    rw [discPullCoeff, hz]
  · filter_upwards [s23_c2_ae_pullback hDK hsub hμ.2, hmemD] with z hz hzD
    have hq : (1 + s27v_dmap z) ^ 2 ≠ 0 := pow_ne_zero 2 (one_add_ne_zero_of_mem_unitDisc hzD)
    rw [discPullCoeff, norm_neg, norm_mul, norm_div, Complex.norm_conj,
      div_self (norm_ne_zero_iff.2 hq), mul_one]
    exact hz

/-- **Existence of disc-normalised solutions**, with the distortion bound `(1+k)/(1-k)`. -/
theorem exists_discNormalizedSolution {μ : ℂ → ℂ} {k : ℝ} (hk₀ : 0 ≤ k) (hk : k < 1)
    (hμ : IsBeltramiCoeff μ unitDisc k) :
    ∃ f, IsDiscNormalizedSolution f μ ∧ IsKQC f unitDisc ((1 + k) / (1 - k)) := by
  obtain ⟨-, hq, himg, hdil, hext⟩ :=
    s27v_fSym_disc hk₀ hk (isBeltramiCoeff_discPullCoeff hμ)
  have hsol : IsDiscNormalizedSolution
      (fun w => s27v_dmap (s27u_fSym (discPullCoeff μ) (s27v_dinv w))) μ := by
    refine ⟨hq, himg, ?_, hext⟩
    filter_upwards [hdil, ae_restrict_mem isOpen_ball.measurableSet] with w h1 h2
    rw [h1, discCoeff_discPullCoeff μ h2]
  exact ⟨_, hsol, abQ_isKQC hk₀ hk hμ hsol⟩

/-- **Uniqueness of disc-normalised solutions**: two of them agree on the disc. -/
theorem discNormalizedSolution_unique {μ f g : ℂ → ℂ} {k : ℝ} (hk₀ : 0 ≤ k) (hk : k < 1)
    (hμ : IsBeltramiCoeff μ unitDisc k) (hf : IsDiscNormalizedSolution f μ)
    (hg : IsDiscNormalizedSolution g μ) : EqOn f g unitDisc := by
  intro z hz
  classical
  set F : ℂ → ℂ → ℂ := fun t => if t = 0 then f else g with hF
  set u : ℕ → ℂ := fun n => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) with hu
  have hu0 : ∀ n, u n ≠ 0 := fun n => by
    simp only [hu]
    exact ofReal_ne_zero.2 (by positivity)
  have hut : Tendsto u atTop (𝓝 0) := by
    have h := (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [ofReal_zero] at h
  have hsol : ∀ t ∈ (univ : Set ℂ), IsDiscNormalizedSolution (F t) ((fun _ => μ) t) := fun t _ => by
    by_cases ht : t = 0
    · simpa [hF, ht] using hf
    · simpa [hF, ht] using hg
  have h := abT_seq (P := univ) (μ := fun _ => μ) hk₀ hk (fun _ _ => hμ)
    (fun _ _ => continuousOn_const) hsol (mem_univ 0) (u := u) (fun _ => mem_univ _) hut hz
  have hc : (fun n => F (u n) z) = fun _ => g z := funext fun n => by simp [hF, hu0 n]
  rw [hc] at h
  have h0 : F 0 z = f z := by simp [hF]
  rw [h0] at h
  exact (tendsto_nhds_unique tendsto_const_nhds h).symm

end Thurston.MS
