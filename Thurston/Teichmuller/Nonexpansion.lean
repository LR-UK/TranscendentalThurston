module

public import Thurston.Teichmuller.PullbackExists
public import Thurston.Teichmuller.TeichDist
public import Thurston.Analysis.DilatationDistance
public import Thurston.Teichmuller.CountFibres

@[expose] public section

/-! # Nonexpansion of the pullback: the analytic core

Let `G : S → X₁` be locally quasiconformal on `V`, and `c : X₁ → X₂` be `K`-quasiconformal.
Compare the pulled-back structures `d₁ = pbData G` and `d₃ = pbData (c ∘ G)`.

* `ae_pbCoeff_dist_le`: in every chart, almost everywhere, the two coefficients are within
  pseudo-hyperbolic distance `(K - 1)/(K + 1)`. On `V` the composition formula moves the
  dilatation by exactly `|μ_c|` (`norm_complexDilatation_comp_sub`). Off `V` both vanish.
-/

universe u v w

open MeasureTheory Filter Set Function Complex LiZhongQC TopologicalSpace SurfaceDynamics
open scoped Topology ComplexConjugate Manifold ContDiff

noncomputable section

namespace Thurston

theorem dz_ne_zero_of_jacobian_pos {f : ℂ → ℂ} {z : ℂ} (h : 0 < jacobian f z) : dz f z ≠ 0 := by
  intro h0
  rw [jacobian, h0, norm_zero] at h
  nlinarith [sq_nonneg ‖dzbar f z‖]

section Core

variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S]
  {X₁ : Type v} [TopologicalSpace X₁] [ChartedSpace ℂ X₁] [IsManifold 𝓘(ℂ) 1 X₁]
  {X₂ : Type w} [TopologicalSpace X₂] [ChartedSpace ℂ X₂] [IsManifold 𝓘(ℂ) 1 X₂]

/-- **The two pulled-back coefficients are close** in the pseudo-hyperbolic sense. -/
theorem ae_pbCoeff_dist_le {K₁ K : ℝ} {G : S → X₁} {V : Set S} (hV : IsOpen V)
    (hG : ContinuousOn G V) (hloc : IsLocallyKQCOn K₁ G V) {c : X₁ ≃ₜ X₂}
    (hc : IsKQuasiconformal K c) (x : S) :
    ∀ᵐ z ∂volume, ‖pbCoeff (c ∘ G) V x z - pbCoeff G V x z‖ ≤
      (K - 1) / (K + 1) * ‖1 - conj (pbCoeff G V x z) * pbCoeff (c ∘ G) V x z‖ := by
  set k := (K - 1) / (K + 1) with hk
  have hK1 : 1 ≤ K := hc.1
  have hk0 : 0 ≤ k := div_nonneg (by linarith) (by linarith)
  have hG₃ : ContinuousOn (c ∘ G) V := c.continuous.comp_continuousOn hG
  have hloc₃ : IsLocallyKQCOn (K₁ * K) (c ∘ G) V := hloc.comp hc
  set P : ℂ → Prop := fun z => ‖pbCoeff (c ∘ G) V x z - pbCoeff G V x z‖ ≤
      k * ‖1 - conj (pbCoeff G V x z) * pbCoeff (c ∘ G) V x z‖ with hPdef
  -- the local statement
  have hlocal : ∀ z₀ ∈ vPart V x, ∃ O : Set ℂ, IsOpen O ∧ z₀ ∈ O ∧
      ∀ᵐ z ∂volume, z ∈ O → P z := by
    intro z₀ hz₀
    obtain ⟨O₁, hO₁o, hz₀₁, -, hO₁D, hF₁, heq₁⟩ := exists_local_pbCoeff hV hG hloc x hz₀
    obtain ⟨O₃, hO₃o, hz₀₃, -, hO₃D, -, heq₃⟩ := exists_local_pbCoeff hV hG₃ hloc₃ x hz₀
    set q₀ := (chartAt ℂ x).symm z₀
    set y₀ := chartAt ℂ (G q₀) with hy₀
    set y₀' := chartAt ℂ (c (G q₀)) with hy₀'
    set F₁ := chartExpr (chartAt ℂ x) y₀ G with hF₁def
    set C₀ := chartExpr y₀ y₀' c with hC₀def
    set O := O₁ ∩ O₃ with hO
    have hOo : IsOpen O := hO₁o.inter hO₃o
    refine ⟨O, hOo, ⟨hz₀₁, hz₀₃⟩, ?_⟩
    have hback : ∀ z ∈ O, y₀.symm (F₁ z) = G ((chartAt ℂ x).symm z) := fun z hz =>
      y₀.left_inv (hO₁D hz.1).2
    have hEq : EqOn (chartExpr (chartAt ℂ x) y₀' (c ∘ G)) (C₀ ∘ F₁) O := fun z hz => by
      simp only [hC₀def, chartExpr, Function.comp_apply]
      rw [hback z hz]
    have hmapsC : ∀ z ∈ O, F₁ z ∈ chartDomain y₀ y₀' c := fun z hz => by
      refine ⟨y₀.map_source (hO₁D hz.1).2, ?_⟩
      simp only [mem_preimage]
      rw [hback z hz]
      exact (hO₃D hz.2).2
    have hC₀ : IsKQC C₀ (chartDomain y₀ y₀' c) K :=
      isKQC_chartExpr hc (IsManifold.chart_mem_maximalAtlas _)
        (IsManifold.chart_mem_maximalAtlas _)
    have hF₁O : IsKQC F₁ O K₁ := t3b_isKQC_restrict hF₁ hOo inter_subset_left
    -- almost-everywhere facts on `O`
    have hF₁ae : ∀ᵐ z ∂volume, z ∈ O → DifferentiableAt ℝ F₁ z ∧ 0 < jacobian F₁ z := by
      filter_upwards [ae_imp_of_ae_restrict (thm9_3_differentiable_ae hF₁O),
        ae_imp_of_ae_restrict (thm9_6_cor2_jacobian_pos hF₁O)] with z h1 h2 hz
      exact ⟨h1 hz, h2 hz⟩
    have hCae : ∀ᵐ z ∂volume, z ∈ O → DifferentiableAt ℝ C₀ (F₁ z) ∧
        0 < jacobian C₀ (F₁ z) ∧ ‖complexDilatation C₀ (F₁ z)‖ ≤ k := by
      refine ae_comp_of_isKQC (p := fun w => DifferentiableAt ℝ C₀ w ∧ 0 < jacobian C₀ w ∧
        ‖complexDilatation C₀ w‖ ≤ k) hF₁O ?_
      filter_upwards [ae_imp_of_ae_restrict (thm9_3_differentiable_ae hC₀),
        ae_imp_of_ae_restrict (thm9_6_cor2_jacobian_pos hC₀),
        ae_imp_of_ae_restrict (isKQC_maxDilatation_le hC₀).2] with w h1 h2 h3 hw
      obtain ⟨z, hz, rfl⟩ := hw
      exact ⟨h1 (hmapsC z hz), h2 (hmapsC z hz), h3 (hmapsC z hz)⟩
    filter_upwards [hF₁ae, hCae] with z h1 h2 hz
    obtain ⟨hdF, hJF⟩ := h1 hz
    obtain ⟨hdC, hJC, hbC⟩ := h2 hz
    have e₁ : pbCoeff G V x z = complexDilatation F₁ z := heq₁ hz.1
    have e₃ : pbCoeff (c ∘ G) V x z = complexDilatation (C₀ ∘ F₁) z := by
      rw [heq₃ hz.2]
      exact complexDilatation_congr (Filter.eventuallyEq_of_mem (hOo.mem_nhds hz) hEq)
    simp only [hPdef, e₁, e₃]
    rw [norm_complexDilatation_comp_sub hdF hdC (dz_ne_zero_of_jacobian_pos hJF)
      (dz_ne_zero_of_jacobian_pos hJC) (norm_complexDilatation_lt_one hJF)
      (norm_complexDilatation_lt_one hJC)]
    exact mul_le_mul_of_nonneg_right hbC (norm_nonneg _)
  -- a countable cover of `vPart V x`
  choose O hOo hzO hP using fun z : vPart V x => hlocal z z.2
  obtain ⟨T, hT, hTU⟩ := isOpen_iUnion_countable O hOo
  have hall : ∀ᵐ z ∂volume, ∀ i ∈ T, z ∈ O i → P z :=
    (ae_ball_iff hT).2 fun i _ => hP i
  filter_upwards [hall] with z hz
  by_cases hzV : z ∈ vPart V x
  · have hz' : z ∈ ⋃ i, O i := mem_iUnion.2 ⟨⟨z, hzV⟩, hzO _⟩
    rw [← hTU] at hz'
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 hz'
    exact hz i hi hzi
  · show P z
    simp only [hPdef, pbCoeff_of_not_mem hzV, sub_zero, norm_zero, mul_zero, map_zero, zero_mul,
      sub_zero, norm_one, mul_one]
    exact hk0

end Core

section Chart

variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The identity of `S`, read between two Beltrami surfaces. -/
def BeltramiData.cmp (d₁ d₃ : BeltramiData S) : BeltramiSurface d₁ ≃ₜ BeltramiSurface d₃ :=
  (BeltramiSurface.toSurface d₁).symm.trans (BeltramiSurface.toSurface d₃)

/-- **Comparison of Beltrami surfaces.** If the coefficients are almost everywhere within
pseudo-hyperbolic distance `k < 1` in every chart, the identity is `(1 + k)/(1 - k)`-QC. -/
theorem BeltramiData.isKQuasiconformal_cmp (d₁ d₃ : BeltramiData S) {k : ℝ} (hk0 : 0 ≤ k)
    (hk1 : k < 1)
    (h : ∀ x, ∀ᵐ z ∂volume, ‖d₃.μ x z - d₁.μ x z‖ ≤ k * ‖1 - conj (d₁.μ x z) * d₃.μ x z‖) :
    IsKQuasiconformal ((1 + k) / (1 - k)) (d₁.cmp d₃) := by
  refine ⟨(one_le_div (by linarith)).2 (by linarith), fun x => ?_⟩
  set xs : S := x with hxs
  set c := BeltramiData.centre xs with hc
  set e : OpenPartialHomeomorph S ℂ := chartAt ℂ xs with he
  set D : Set ℂ := unitDisc ∩ (fun u => u + c) ⁻¹' e.target with hD
  have hDo : IsOpen D :=
    Metric.isOpen_ball.inter (e.open_target.preimage (continuous_id.add continuous_const))
  have hDΔ : D ⊆ unitDisc := inter_subset_left
  have hA : IsKQC (d₃.sol xs) D d₃.K := t3b_isKQC_restrict (d₃.isKQC_sol xs) hDo hDΔ
  have hB : IsKQC (d₁.sol xs) D d₁.K := t3b_isKQC_restrict (d₁.isKQC_sol xs) hDo hDΔ
  have hdist : ∀ᵐ u ∂volume, u ∈ D →
      ‖complexDilatation (d₃.sol xs) u - complexDilatation (d₁.sol xs) u‖ ≤
        k * ‖1 - conj (complexDilatation (d₁.sol xs) u) * complexDilatation (d₃.sol xs) u‖ := by
    have ht := (measurePreserving_add_right volume c).quasiMeasurePreserving.ae (h xs)
    filter_upwards [ht, d₁.ae_complexDilatation_sol xs, d₃.ae_complexDilatation_sol xs]
      with u h0 h1 h3 hu
    rw [h1 (hDΔ hu), h3 (hDΔ hu), BeltramiData.discCoeff, BeltramiData.discCoeff]
    exact h0
  have hK := isKQC_comp_invFunOn_of_dilatation_dist hA hB hk0 hk1 hdist
  -- the local expression is `w₃ ∘ w₁⁻¹` on its domain
  have hinj : InjOn (d₁.sol xs) D := (d₁.isHomeomorphOnto_sol xs).2.1.mono hDΔ
  have key : ∀ v ∈ localDomain (d₁.cmp d₃) x, ∃ u ∈ D, d₁.sol xs u = v ∧
      localExpr (d₁.cmp d₃) x v = d₃.sol xs u := by
    intro v hv
    have hvt : v ∈ (d₁.newChart xs).target := hv.1
    set p : S := (d₁.newChart xs).symm v with hp
    have hpx : p ∈ (d₁.newChart xs).source := (d₁.newChart xs).map_target hvt
    have hvp : d₁.newChart xs p = v := (d₁.newChart xs).right_inv hvt
    obtain ⟨hps, hpu⟩ := (d₁.mem_newChart_source_iff xs p).1 hpx
    refine ⟨e p - c, ⟨hpu, ?_⟩, ?_, ?_⟩
    · show e p - c + c ∈ e.target
      rw [sub_add_cancel]; exact e.map_source hps
    · rw [← hvp, BeltramiData.newChart_apply]
    · show d₃.newChart xs ((d₁.newChart xs).symm v) = _
      rw [BeltramiData.newChart_apply]
  have hsub : localDomain (d₁.cmp d₃) x ⊆ d₁.sol xs '' D := fun v hv => by
    obtain ⟨u, hu, rfl, -⟩ := key v hv
    exact mem_image_of_mem _ hu
  have hLo : IsOpen (localDomain (d₁.cmp d₃) x) :=
    isOpen_localDomain (d₁.cmp d₃).continuous x
  refine ad_isKQC_congr (t3b_isKQC_restrict hK hLo hsub) fun v hv => ?_
  obtain ⟨u, hu, rfl, hval⟩ := key v hv
  rw [hval, Function.comp_apply, hinj.leftInvOn_invFunOn hu]

end Chart

section Pullback

variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S]
  {X₁ : Type v} [TopologicalSpace X₁] [ChartedSpace ℂ X₁] [IsManifold 𝓘(ℂ) 1 X₁]
  {X₂ : Type w} [TopologicalSpace X₂] [ChartedSpace ℂ X₂] [IsManifold 𝓘(ℂ) 1 X₂]

/-- **The pulled-back structures of `G` and `c ∘ G` are `K`-comparable.** -/
theorem isKQuasiconformal_cmp_pbData {K₁ K₃ K : ℝ} (hK₁ : 1 ≤ K₁) (hK₃ : 1 ≤ K₃) {G : S → X₁}
    {V : Set S} (hV : IsOpen V) (hG : ContinuousOn G V) (hloc : IsLocallyKQCOn K₁ G V)
    {c : X₁ ≃ₜ X₂} (hc : IsKQuasiconformal K c) (hG₃ : ContinuousOn (c ∘ G) V)
    (hloc₃ : IsLocallyKQCOn K₃ (c ∘ G) V) :
    IsKQuasiconformal K ((pbData hK₁ hV hG hloc).cmp (pbData hK₃ hV hG₃ hloc₃)) := by
  have hK : 1 ≤ K := hc.1
  have hk0 : 0 ≤ (K - 1) / (K + 1) := div_nonneg (by linarith) (by linarith)
  have hk1 : (K - 1) / (K + 1) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have e : (1 + (K - 1) / (K + 1)) / (1 - (K - 1) / (K + 1)) = K := by
    field_simp
    ring
  rw [← e]
  exact BeltramiData.isKQuasiconformal_cmp _ _ hk0 hk1
    fun x => ae_pbCoeff_dist_le hV hG hloc hc x

end Pullback

section Nonexpansion

variable {S : Type u} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℂ) ω S]

/-- The hyperbolicity inputs of the descent theorem, for every marked pullback pair, in the form
of holomorphic disc covers. This is weaker than hyperbolic complements
(`DescentHyp.of_isHyperbolicCompl`). At the frontier of `ψ(W_reg)` it allows either comparison
surfaces or isolated punctures. It holds for every non-exceptional type
(`descentHyp_of_nonexceptional`). -/
def DescentHyp (A : Set S) (f : LocalMap S) : Prop :=
  ∀ m m' : MarkedStructure S, IsMarkedPullback f m m' →
    (∃ π : ℂ → m.carrier, MS.IsHoloDiscCover (m.marking '' A) π) ∧
      ((∀ p ∈ frontier (pbDomain f A m'), ∃ (B : Set m'.carrier) (πp : ℂ → m'.carrier),
        p ∉ B ∧ Disjoint (pbDomain f A m') B ∧ MS.IsHoloDiscCover B πp) ∨
      ∀ p ∈ frontier (pbDomain f A m'), ∀ᶠ y in 𝓝[≠] p, y ∈ pbDomain f A m')

/-- Hyperbolic complements give `DescentHyp`. -/
theorem DescentHyp.of_isHyperbolicCompl {A : Set S} {f : LocalMap S}
    (h : ∀ m m' : MarkedStructure S, IsMarkedPullback f m m' →
      IsHyperbolicCompl (m.marking '' A) ∧
        ∀ p ∈ frontier (pbDomain f A m'), ∃ B : Set m'.carrier,
          p ∉ B ∧ Disjoint (pbDomain f A m') B ∧ IsHyperbolicCompl B) :
    DescentHyp A f := fun m m' hpb =>
  ⟨(h m m' hpb).1.exists_isHoloDiscCover, Or.inl (exists_compCovers_of_hyperbolic (h m m' hpb).2)⟩

/-- **Nonexpansion of the pullback.** For marked pullbacks `n₁`, `n₂` of `m₁`, `m₂`,
`d(n₁, n₂) ≤ d(m₁, m₂)`. -/
theorem teichDist_le_of_isMarkedPullback {A : Set S} (hA : A.Finite) (f : LocalMap S)
    (hf : Continuous f.map) (hsing : f.singularValues ⊆ A)
    (hfwd : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A) (hopen : IsOpenMap f.map)
    {K₀ : ℝ} (hK₀ : 1 ≤ K₀) (hfqc : IsLocallyKQCOn K₀ f.totalize (regDomain f A))
    (hdisc : ∀ x ∈ (f.source : Set S), f.totalize x ∈ A →
      ∀ᶠ y in 𝓝[≠] x, y ∈ regDomain f A)
    (hhyp : DescentHyp A f) {m₁ m₂ n₁ n₂ : MarkedStructure S}
    (hn₁ : IsMarkedPullback f m₁ n₁) (hn₂ : IsMarkedPullback f m₂ n₂) :
    MarkedStructure.teichDist A n₁ n₂ ≤ MarkedStructure.teichDist A m₁ m₂ := by
  have hAc : IsClosed A := hA.isClosed
  have hV : IsOpen (regDomain f A) := isOpen_regDomain hf hAc
  have htot : ContinuousOn f.totalize (regDomain f A) :=
    (f.continuousOn_totalize hf).mono inter_subset_left
  -- descent, packaged
  have hdesc : ∀ {a b a' b' : MarkedStructure S}, MarkedStructure.Equiv A a b →
      IsMarkedPullback f a a' → IsMarkedPullback f b b' → MarkedStructure.Equiv A a' b' :=
    fun hab ha hb => MarkedStructure.Equiv.of_isMarkedPullback_of_isOpenMap_disc hA f hf hsing hfwd
      hopen hab ha hb (hhyp _ _ ha).1 (hhyp _ _ ha).2
  -- the bound for each admissible dilatation
  have hbound : ∀ K ∈ MarkedStructure.dilSet A m₁ m₂,
      MarkedStructure.teichDist A n₁ n₂ ≤ Real.log K / 2 := by
    rintro K ⟨c, hc, hiso⟩
    obtain ⟨K₁, hφ₁⟩ := m₁.isQuasiconformal
    -- the auxiliary structure `m₃ = (X₂, c ∘ φ₁)`
    let m₃ : MarkedStructure S :=
      { carrier := m₂.carrier, marking := m₁.marking.trans c,
        isQuasiconformal := ⟨_, hφ₁.trans hc⟩ }
    have h₃₂ : MarkedStructure.Equiv A m₃ m₂ :=
      ⟨Diffeomorph.refl 𝓘(ℂ) m₂.carrier ω, hiso.congr fun x => by simp [m₃]⟩
    -- the constructed pullbacks
    have hK₁' : 1 ≤ K₀ * K₁ := one_le_mul_of_one_le_of_one_le hK₀ hφ₁.1
    have hφ₃ : IsKQuasiconformal (K₁ * K) m₃.marking := hφ₁.trans hc
    have hK₃' : 1 ≤ K₀ * (K₁ * K) := one_le_mul_of_one_le_of_one_le hK₀ hφ₃.1
    have hp₁ := isMarkedPullback_pbData hAc f hf hfqc hdisc m₁ hφ₁ hK₁'
    have hp₃ := isMarkedPullback_pbData hAc f hf hfqc hdisc m₃ hφ₃ hK₃'
    set d₁ := pbData hK₁' hV (m₁.marking.continuous.comp_continuousOn htot)
      (hfqc.comp hφ₁) with hd₁
    set d₃ := pbData hK₃' hV (m₃.marking.continuous.comp_continuousOn htot)
      (hfqc.comp hφ₃) with hd₃
    have hcmp : IsKQuasiconformal K (d₁.cmp d₃) :=
      isKQuasiconformal_cmp_pbData hK₁' hK₃' hV _ (hfqc.comp hφ₁) hc _ (hfqc.comp hφ₃)
    have hcomp : MarkedStructure.KComparable A K d₁.toMarkedStructure d₃.toMarkedStructure :=
      ⟨d₁.cmp d₃, hcmp, (IsotopicToIdRel.refl A).congr fun _ => rfl⟩
    have e₁ : MarkedStructure.Equiv A n₁ d₁.toMarkedStructure :=
      hdesc (MarkedStructure.Equiv.refl m₁) hn₁ hp₁
    have e₃ : MarkedStructure.Equiv A d₃.toMarkedStructure n₂ := hdesc h₃₂ hp₃ hn₂
    rw [MarkedStructure.teichDist_congr_left e₁, ← MarkedStructure.teichDist_congr_right e₃]
    exact MarkedStructure.teichDist_le hcomp
  -- pass to the infimum
  have hpos : 0 < MarkedStructure.extDil A m₁ m₂ :=
    lt_of_lt_of_le one_pos (MarkedStructure.one_le_extDil m₁ m₂)
  have hexp : Real.exp (2 * MarkedStructure.teichDist A n₁ n₂) ≤ MarkedStructure.extDil A m₁ m₂ := by
    refine le_csInf (MarkedStructure.dilSet_nonempty m₁ m₂) fun K hK => ?_
    have h1 := hbound K hK
    have hK1 : (0 : ℝ) < K := lt_of_lt_of_le one_pos (MarkedStructure.KComparable.one_le hK)
    rw [← Real.exp_log hK1]
    exact Real.exp_le_exp.2 (by linarith)
  have h2 := (Real.le_log_iff_exp_le hpos).2 hexp
  simp only [MarkedStructure.teichDist] at h2 ⊢
  linarith

end Nonexpansion

end Thurston

end
