module

public import Thurston.Analysis.RoydenQC
public import Thurston.Analysis.GenPartialsConverse
public import LiZhongQC.Ch02.S13_Representation

@[expose] public section

/-! # Royden's glueing lemma, geometric form

**Royden's glueing lemma** (Bers, attributing it to Royden; Rempe, *Rigidity of escaping
dynamics*, Acta Math. 2009, Proposition 2.10), with the identity as the reference map:
* let `Ω ⊆ ℂ` be open and `U ⊆ Ω`;
* let `g` be a homeomorphism of `Ω` onto `g(Ω)` that is the identity on `Ω ∖ U`;
* let `g` be `K`-quasiconformal on `U` in Li–Zhong's geometric sense.

Then `g` is `K`-quasiconformal on `Ω` (`Thurston.isKQC_of_glueing`), even when `Ω ∖ U` has positive
area. `Thurston.isKQC_of_glueing_homeomorph` is the form for a homeomorphism of `ℂ`.

**Proof.**
* The analytic form `Thurston.isQuasiregularOn_of_glueing` gives a weak derivative `D` of `g` on
  `Ω`, locally `L²`, with `|∂̄g| ≤ k |∂g|` a.e., `k = (K-1)/(K+1)`.
* `Thurston.hasGenPartials_of_hasWeakFDerivOn` turns `D` into `L²` generalized partials, so `g` is
  an `L²` generalized homeomorphic solution of the Beltrami equation with `μ = ∂̄g/∂g`, `|μ| ≤ k`.
* Li–Zhong's Theorem 10.2 (⇐) (`LiZhongQC.thm10_2_isKQC_of_genHomeoSolution`, §13) gives
  `(1+k)/(1-k) = K`-quasiconformality.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace Thurston

/-- A real-linear map of `ℂ` is determined by its partials. -/
theorem partialsCLM_apply_one_apply_I (A : ℂ → ℂ →L[ℝ] ℂ) (z : ℂ) :
    partialsCLM (fun z => A z 1) (fun z => A z Complex.I) z = A z := by
  ext1 v
  have hv : v = (v.re : ℝ) • (1 : ℂ) + (v.im : ℝ) • Complex.I := by
    apply Complex.ext <;> simp
  rw [partialsCLM_apply]
  conv_rhs => rw [hv, map_add, map_smul, map_smul]

/-- An `L²_loc` weak derivative has `L²` partials on compact sets. -/
theorem memLp_two_apply_of_locallyIntegrableOn {Ω : Set ℂ} {D : ℂ → ℂ →L[ℝ] ℂ}
    (hDm : ∀ v : ℂ, LocallyIntegrableOn (fun z => D z v) Ω volume)
    (hL2 : LocallyIntegrableOn (fun z => ‖D z‖ ^ 2) Ω volume) {C : Set ℂ} (hCΩ : C ⊆ Ω)
    (hC : IsCompact C) (v : ℂ) (hv : ‖v‖ = 1) : MemLp (fun z => D z v) 2 (volume.restrict C) := by
  have hm : AEStronglyMeasurable (fun z => D z v) (volume.restrict C) :=
    ((hDm v).integrableOn_compact_subset hCΩ hC).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hm).2 ?_
  refine Integrable.mono' (hL2.integrableOn_compact_subset hCΩ hC) (hm.norm.pow 2)
    (Eventually.of_forall fun z => ?_)
  have h1 : ‖D z v‖ ≤ ‖D z‖ := by
    simpa [hv] using (D z).le_opNorm v
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

/-- **Royden's glueing lemma, geometric form.** Let `Ω ⊆ ℂ` be open, `U ⊆ Ω`, and `g` a
homeomorphism of `Ω` onto `g(Ω)` that is the identity on `Ω ∖ U` and `K`-quasiconformal on `U`
(Li–Zhong's geometric definition). Then `g` is `K`-quasiconformal on `Ω`. -/
theorem isKQC_of_glueing {Ω U : Set ℂ} (hΩ : IsOpen Ω) (hUΩ : U ⊆ Ω) {g : ℂ → ℂ}
    (hg : LiZhongQC.IsHomeomorphOnto g Ω (g '' Ω)) (hid : ∀ x ∈ Ω, x ∉ U → g x = x) {K : ℝ}
    (hK : LiZhongQC.IsKQC g U K) : LiZhongQC.IsKQC g Ω K := by
  have hK1 : 1 ≤ K := hK.2.1
  obtain ⟨_, -, D, hD, hL2, hdil⟩ := isQuasiregularOn_of_glueing hΩ hUΩ hg.1 hid hK
  set k := (K - 1) / (K + 1) with hk
  have hk0 : 0 ≤ k := div_nonneg (by linarith) (by linarith)
  have hk1 : k < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hDm : ∀ v : ℂ, LocallyIntegrableOn (fun z => D z v) Ω volume := fun v =>
    (TauCeti.hasWeakFDerivOn_iff.1 hD v).locallyIntegrableOn_deriv
  have hgp : LiZhongQC.HasGenPartials g (fun z => D z 1) (fun z => D z Complex.I) Ω 2 :=
    hasGenPartials_of_hasWeakFDerivOn hΩ (by norm_num) (by norm_num) hg.1 hD fun C hCΩ hC =>
      ⟨memLp_two_apply_of_locallyIntegrableOn hDm hL2 hCΩ hC 1 (by simp),
        memLp_two_apply_of_locallyIntegrableOn hDm hL2 hCΩ hC Complex.I (by simp)⟩
  set a : ℂ → ℂ := fun z => D z 1
  set b : ℂ → ℂ := fun z => D z Complex.I
  set μ : ℂ → ℂ := fun z => LiZhongQC.genDzbar a b z / LiZhongQC.genDz a b z with hμdef
  have hDz : ∀ z, partialsCLM a b z = D z := fun z => partialsCLM_apply_one_apply_I D z
  have hnorm : ∀ z, ‖LiZhongQC.genDzbar a b z‖ = ‖(D z).complexAntilinearPart‖ ∧
      ‖LiZhongQC.genDz a b z‖ = ‖(D z).complexLinearPart‖ := fun z => by
    rw [← norm_complexAntilinearPart_partialsCLM, ← norm_complexLinearPart_partialsCLM,
      hDz]
    exact ⟨rfl, rfl⟩
  have hμm : AEStronglyMeasurable μ (volume.restrict Ω) := by
    have ha := (hDm 1).aestronglyMeasurable.aemeasurable
    have hb := (hDm Complex.I).aestronglyMeasurable.aemeasurable
    have hdz : AEMeasurable (LiZhongQC.genDz a b) (volume.restrict Ω) :=
      (ha.sub (hb.const_mul Complex.I)).div_const 2
    have hdzb : AEMeasurable (LiZhongQC.genDzbar a b) (volume.restrict Ω) :=
      (ha.add (hb.const_mul Complex.I)).div_const 2
    exact (hdzb.div hdz).aestronglyMeasurable
  have hμ : LiZhongQC.IsBeltramiCoeff μ Ω k := by
    refine ⟨hμm, ?_⟩
    filter_upwards [hdil] with z hz
    rw [← (hnorm z).1, ← (hnorm z).2] at hz
    show ‖LiZhongQC.genDzbar a b z / LiZhongQC.genDz a b z‖ ≤ k
    rw [norm_div]
    rcases eq_or_ne ‖LiZhongQC.genDz a b z‖ 0 with h0 | h0
    · rw [h0, div_zero]
      exact hk0
    · exact (div_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) h0.symm)).2 hz
  have heq : ∀ᵐ z ∂(volume.restrict Ω),
      LiZhongQC.genDzbar a b z = μ z * LiZhongQC.genDz a b z := by
    filter_upwards [hdil] with z hz
    rw [← (hnorm z).1, ← (hnorm z).2] at hz
    rcases eq_or_ne (LiZhongQC.genDz a b z) 0 with h0 | h0
    · rw [h0, norm_zero, mul_zero] at hz
      rw [h0, mul_zero]
      exact norm_le_zero_iff.1 hz
    · show _ = LiZhongQC.genDzbar a b z / LiZhongQC.genDz a b z * LiZhongQC.genDz a b z
      rw [div_mul_cancel₀ _ h0]
  have hres := LiZhongQC.thm10_2_isKQC_of_genHomeoSolution hΩ hk0 hk1 hμ ⟨hg, a, b, hgp, heq⟩
  have e : (1 + k) / (1 - k) = K := by
    rw [hk]
    field_simp
    ring
  rwa [e] at hres

/-- A homeomorphism of `ℂ` is a homeomorphism of every set onto its image. -/
theorem isHomeomorphOnto_homeomorph (g : ℂ ≃ₜ ℂ) (Ω : Set ℂ) :
    LiZhongQC.IsHomeomorphOnto g Ω (g '' Ω) := by
  refine ⟨g.continuous.continuousOn, g.injective.injOn, rfl, ?_⟩
  refine g.symm.continuous.continuousOn.congr ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [g.symm_apply_apply]
  exact g.injective.injOn.leftInvOn_invFunOn hx

/-- **Royden's glueing lemma** for a homeomorphism of `ℂ`: if `g` is the identity on `Ω ∖ U` and
`K`-quasiconformal on `U ⊆ Ω`, then it is `K`-quasiconformal on the open set `Ω`. With `Ω = ℂ`:
a homeomorphism of `ℂ` that is `K`-quasiconformal on `U` and the identity off `U` is
`K`-quasiconformal on `ℂ`. -/
theorem isKQC_of_glueing_homeomorph {Ω U : Set ℂ} (hΩ : IsOpen Ω) (hUΩ : U ⊆ Ω) (g : ℂ ≃ₜ ℂ)
    (hid : ∀ x ∈ Ω, x ∉ U → g x = x) {K : ℝ} (hK : LiZhongQC.IsKQC g U K) :
    LiZhongQC.IsKQC g Ω K :=
  isKQC_of_glueing hΩ hUΩ (isHomeomorphOnto_homeomorph g Ω) hid hK

/-- **Royden's glueing lemma** on the plane: a homeomorphism of `ℂ` that is the identity off `U`
and `K`-quasiconformal on `U` is `K`-quasiconformal on `ℂ`. -/
theorem isKQC_univ_of_glueing {U : Set ℂ} (g : ℂ ≃ₜ ℂ) (hid : ∀ x, x ∉ U → g x = x) {K : ℝ}
    (hK : LiZhongQC.IsKQC g U K) : LiZhongQC.IsKQC g univ K :=
  isKQC_of_glueing_homeomorph isOpen_univ (subset_univ U) g (fun x _ hx => hid x hx) hK

end Thurston
