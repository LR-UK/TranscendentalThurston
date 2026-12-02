module

public import LiZhongQC.Lemmas.FiniteTypeTeichData
public import Thurston.Teichmuller.LZProper

@[expose] public section

/-! # Comparing two stretches of one Teichmüller direction

The chart comparison follows the calculation of Li–Zhong's
`s82td_same_data_mdiff_regular`, using the relative stretch in place of
the identity.
-/

open Set Filter Function Topology LiZhongQC
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace Thurston

universe u

private theorem stretchSign_naturalParameter
    {Y : Type u} [TopologicalSpace Y] [ChartedSpace ℂ Y] {q : Y → ℂ → ℂ}
    {p : Y} {ζ : ℂ → ℂ} (hζ : IsNaturalParameterAt q p ζ)
    {ε : ℂ} (hε : ε = 1 ∨ ε = -1) : IsNaturalParameterAt q p (fun z => ε * ζ z) := by
  obtain ⟨hζa, hζ₀, hζd, hζlaw⟩ := hζ
  have he₀ : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have he₂ : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  refine ⟨analyticAt_const.mul hζa, by simp [hζ₀], ?_, ?_⟩
  · rw [deriv_const_mul _ hζa.differentiableAt]
    exact mul_ne_zero he₀ hζd
  · filter_upwards [hζlaw,
      Complex.analyticAt_iff_eventually_differentiableAt.1 hζa] with z hz hzD
    rw [deriv_const_mul _ hzD, mul_pow, he₂, one_mul, hz]

/-- Two maps stretching the same differential at parameters `k ≤ l`
differ by a quasiconformal map with the ratio of their stretches. -/
theorem isKQCRS_comparison_of_same_teich_direction
    {X Y Z : Type u} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    [TopologicalSpace Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]
    {f₁ : X ≃ₜ Y} {f₂ : X ≃ₜ Z} {q : X → ℂ → ℂ} {q₁' : Y → ℂ → ℂ} {q₂' : Z → ℂ → ℂ}
    {k l : ℝ} (h₁ : IsTeichmullerMap f₁ q q₁' k) (h₂ : IsTeichmullerMap f₂ q q₂' l)
    (hkl : k ≤ l) :
    IsKQCRS (f₁.symm.trans f₂) (((1 + l) / (1 - l)) / ((1 + k) / (1 - k))) := by
  let t := (l - k) / (1 - k * l)
  have hk := h₁.k_lt_one
  have hl := h₂.k_lt_one
  have hk₀ := h₁.k_nonneg
  have hl₀ := h₂.k_nonneg
  have hD : 0 < 1 - k * l := by nlinarith [mul_nonneg hk₀ (sub_nonneg.mpr hl.le)]
  have ht₀ : 0 ≤ t := div_nonneg (sub_nonneg.2 hkl) hD.le
  have ht : t < 1 := by
    apply (div_lt_one hD).2
    nlinarith [mul_pos (sub_pos.2 hl) (show 0 < 1 + k by linarith)]
  have hK : (1 + t) / (1 - t) * ((1 + k) / (1 - k)) = (1 + l) / (1 - l) := by
    have ht' : 1 - t ≠ 0 := sub_ne_zero.mpr ht.ne'
    apply (eq_div_iff (sub_ne_zero.mpr hl.ne')).2
    field_simp [ht', sub_ne_zero.mpr hk.ne']
    dsimp [t]
    have hD' : 1 - l * k ≠ 0 := by simpa only [mul_comm l k] using hD.ne'
    field_simp [hD.ne', hD']
    <;> ring
  have heK : (1 + t) / (1 - t) = ((1 + l) / (1 - l)) / ((1 + k) / (1 - k)) := by
    apply (eq_div_iff (by positivity)).2
    exact hK
  have hStretch (z : ℂ) : teichStretch t (teichStretch k z) = teichStretch l z := by
    apply Complex.ext
    · rw [(s26u_teichStretch_real_form ht _).1, (s26u_teichStretch_real_form hk _).1,
        (s26u_teichStretch_real_form hl _).1, ← mul_assoc, hK]
    · rw [(s26u_teichStretch_real_form ht _).2, (s26u_teichStretch_real_form hk _).2,
        (s26u_teichStretch_real_form hl _).2]
  obtain ⟨x₀, hx₀, -⟩ := s82td_common_regular h₁.initial h₁.initial h₁.initial_ne h₁.initial_ne
  have hne₁ : q₁' ≠ 0 := by
    intro hzero
    have hp := (h₁.regular x₀ hx₀).1
    rw [hzero] at hp
    exact hp rfl
  rw [← heK]
  refine s82td_u_isKQCRS (e := f₁.symm.trans f₂) (q' := q₂') h₁.terminal hne₁ ht₀ ht ?_
  intro y hy
  obtain ⟨p, rfl⟩ := f₁.surjective y
  have hp : IsRegularPoint q p := by
    obtain ⟨n, ζ, E, hP⟩ := s26d_a_data_exists h₁.initial h₁.initial_ne p
    obtain ⟨m, ζ', E', hQ⟩ := s26d_a_data_exists h₁.terminal hne₁ (f₁ p)
    have hEq : n = m := by
      have hn := h₁.zero p n hP.order
      have hm := hQ.order
      change meromorphicOrderAt (q₁' (f₁ p)) (chartAt ℂ (f₁ p) (f₁ p)) = ((n : ℤ) : WithTop ℤ) at hn
      change meromorphicOrderAt (q₁' (f₁ p)) (chartAt ℂ (f₁ p) (f₁ p)) = ((m : ℤ) : WithTop ℤ) at hm
      exact_mod_cast WithTop.coe_injective (hn.symm.trans hm)
    exact hP.regular_iff.2 (hEq.trans (hQ.regular_iff.1 hy))
  obtain ⟨-, ζ, ζ₁', hζ, hζ₁', hrel₁⟩ := h₁.regular p hp
  obtain ⟨hreg, ζ₂, ζ₂', hζ₂, hζ₂', hrel₂⟩ := h₂.regular p hp
  have hy₂ : (f₁.symm.trans f₂) (f₁ p) = f₂ p := by simp
  rw [hy₂]
  have hkey := eq25_3_natural_parameter_unique hζ₂.1 hζ.1 hζ₂.2.1 hζ.2.1 hζ₂.2.2.2 hζ.2.2.2 hp
  obtain ⟨ε, hε, hεe⟩ : ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ ∀ᶠ z in 𝓝 (chartAt ℂ p p), ζ₂ z = ε * ζ z := by
    rcases hkey with h | h
    · exact ⟨1, Or.inl rfl, h.mono fun z hz => by rw [hz, one_mul]⟩
    · exact ⟨-1, Or.inr rfl, h.mono fun z hz => by rw [hz, neg_one_mul]⟩
  have hSign (z : ℂ) : ε * teichStretch l (ε * z) = teichStretch l z := by
    rcases hε with rfl | rfl
    · simp
    · have he : teichStretch l ((-1 : ℂ) * z) = (-1 : ℂ) * teichStretch l z := by
        simpa [teichStretch] using eq26_4 l (-1 : ℂ) (Or.inr rfl) 0 z
      rw [he]
      simp
  have hc₁ : chartAt ℂ (f₁ p) (f₁ p) ∈ (chartAt ℂ (f₁ p)).target :=
    (chartAt ℂ (f₁ p)).map_source (mem_chart_source ℂ (f₁ p))
  have hyy : (chartAt ℂ (f₁ p)).symm (chartAt ℂ (f₁ p) (f₁ p)) = f₁ p :=
    (chartAt ℂ (f₁ p)).left_inv (mem_chart_source ℂ (f₁ p))
  have hs1 : ContinuousAt (chartAt ℂ (f₁ p)).symm (chartAt ℂ (f₁ p) (f₁ p)) :=
    (chartAt ℂ (f₁ p)).continuousAt_symm hc₁
  have hzs : f₁.symm ((chartAt ℂ (f₁ p)).symm (chartAt ℂ (f₁ p) (f₁ p))) = p := by
    rw [hyy, f₁.symm_apply_apply]
  have hcz : ContinuousAt (fun w => f₁.symm ((chartAt ℂ (f₁ p)).symm w)) (chartAt ℂ (f₁ p) (f₁ p)) :=
    ContinuousAt.comp (g := ⇑f₁.symm) (f := (chartAt ℂ (f₁ p)).symm) f₁.symm.continuous.continuousAt hs1
  have hzc : ContinuousAt (fun w => chartAt ℂ p (f₁.symm ((chartAt ℂ (f₁ p)).symm w)))
      (chartAt ℂ (f₁ p) (f₁ p)) := by
    refine ContinuousAt.comp (f := fun w => f₁.symm ((chartAt ℂ (f₁ p)).symm w)) ?_ hcz
    rw [hzs]
    exact (chartAt ℂ p).continuousAt (mem_chart_source ℂ p)
  have hz0 : chartAt ℂ p (f₁.symm ((chartAt ℂ (f₁ p)).symm (chartAt ℂ (f₁ p) (f₁ p)))) = chartAt ℂ p p := by
    rw [hzs]
  have hsrc : ∀ᶠ w in 𝓝 (chartAt ℂ (f₁ p) (f₁ p)),
      w ∈ (chartAt ℂ (f₁ p)).target ∧ f₁.symm ((chartAt ℂ (f₁ p)).symm w) ∈ (chartAt ℂ p).source := by
    refine Filter.inter_mem ((chartAt ℂ (f₁ p)).open_target.mem_nhds hc₁) (hcz.preimage_mem_nhds ?_)
    rw [hzs]
    exact (chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p)
  have hz_ev : ∀ {P : ℂ → Prop}, (∀ᶠ x in 𝓝 (chartAt ℂ p p), P x) →
      ∀ᶠ w in 𝓝 (chartAt ℂ (f₁ p) (f₁ p)), P (chartAt ℂ p (f₁.symm ((chartAt ℂ (f₁ p)).symm w))) := by
    intro P hP
    rw [← hz0] at hP
    exact hzc.tendsto.eventually hP
  have hL₁ : ∀ᶠ w in 𝓝 (chartAt ℂ (f₁ p) (f₁ p)),
      localMapExpr f₁ p (chartAt ℂ p (f₁.symm ((chartAt ℂ (f₁ p)).symm w))) = w := by
    filter_upwards [hsrc] with w hw
    show chartAt ℂ (f₁ p) (f₁ ((chartAt ℂ p).symm (chartAt ℂ p (f₁.symm ((chartAt ℂ (f₁ p)).symm w))))) = w
    rw [(chartAt ℂ p).left_inv hw.2, f₁.apply_symm_apply, (chartAt ℂ (f₁ p)).right_inv hw.1]
  have hL₂ : ∀ᶠ w in 𝓝 (chartAt ℂ (f₁ p) (f₁ p)),
      localMapExpr f₂ p (chartAt ℂ p (f₁.symm ((chartAt ℂ (f₁ p)).symm w))) =
        chartAt ℂ (f₂ p) ((f₁.symm.trans f₂) ((chartAt ℂ (f₁ p)).symm w)) := by
    filter_upwards [hsrc] with w hw
    show chartAt ℂ (f₂ p) (f₂ ((chartAt ℂ p).symm (chartAt ℂ p (f₁.symm ((chartAt ℂ (f₁ p)).symm w))))) = _
    rw [(chartAt ℂ p).left_inv hw.2]
    rfl
  refine ⟨hreg, ζ₁', fun z => ε * ζ₂' z, hζ₁', stretchSign_naturalParameter hζ₂' hε, ?_⟩
  filter_upwards [hL₁, hL₂, hz_ev hrel₁, hz_ev hrel₂, hz_ev hεe] with w ha hb hc hd he
  unfold localMapExpr
  rw [hy₂]
  change ε * ζ₂' (chartAt ℂ (f₂ p) ((f₁.symm.trans f₂) ((chartAt ℂ (f₁ p)).symm w))) =
    teichStretch t (ζ₁' w)
  rw [← hb, hd, he, hSign, ← hStretch, ← hc, ha]

/-- Two marked deformations in the same direction are separated by at
most the logarithm of the ratio of their horizontal stretches. -/
theorem teichDistanceFT_le_log_ratio_same_direction
    {X : Type u} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    {g n m : ℕ} (A B : MarkedFiniteTypeRS X g n m)
    {f₁ : X ≃ₜ A.X.carrier} {f₂ : X ≃ₜ B.X.carrier}
    {q : X → ℂ → ℂ} {q₁' : A.X.carrier → ℂ → ℂ} {q₂' : B.X.carrier → ℂ → ℂ}
    {k l : ℝ} (h₁ : IsTeichmullerMap f₁ q q₁' k) (h₂ : IsTeichmullerMap f₂ q q₂' l)
    (hkl : k ≤ l) (hA : (A.marking : C(X, A.X.carrier)).Homotopic f₁)
    (hB : (B.marking : C(X, B.X.carrier)).Homotopic f₂) :
    teichDistanceFT (Quot.mk _ A) (Quot.mk _ B) ≤
      (1 / 2 : ℝ) * Real.log (((1 + l) / (1 - l)) / ((1 + k) / (1 - k))) := by
  letI : T2Space A.X.carrier := f₁.t2Space
  letI : ConnectedSpace A.X.carrier := f₁.surjective.connectedSpace f₁.continuous
  let F := f₁.symm.trans f₂
  let K := ((1 + l) / (1 - l)) / ((1 + k) / (1 - k))
  have hF : IsKQCRS F K := isKQCRS_comparison_of_same_teich_direction h₁ h₂ hkl
  have hFhom : ((A.marking.trans F : X ≃ₜ B.X.carrier) : C(X, B.X.carrier)).Homotopic
      (B.marking : C(X, B.X.carrier)) := by
    have hh := (ContinuousMap.Homotopic.refl (F : C(A.X.carrier, B.X.carrier))).comp hA
    have hc : (F : C(A.X.carrier, B.X.carrier)).comp (f₁ : C(X, A.X.carrier)) =
        (f₂ : C(X, B.X.carrier)) := by
      ext x
      simp [F]
    rw [hc] at hh
    exact hh.trans hB.symm
  let p : TeichSpaceFiniteType X g n m := Quot.mk _ A
  let p' : TeichSpaceFiniteType X g n m := Quot.mk _ B
  have hQ : IsQCRS F := ⟨K, hF⟩
  have hD := maxDilatationRS_le hF
  have hfin : maxDilatationRS F ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hD
  have hL : 1 ≤ maxDilatationRS F := s29_m_one_le_maxDilatationRS hQ
  have hT : (maxDilatationRS F).toReal ≤ K := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hD
    rwa [ENNReal.toReal_ofReal (zero_le_one.trans hF.1)] at hh
  have hpos : 0 < (maxDilatationRS F).toReal := ENNReal.toReal_pos (ne_zero_of_lt (zero_lt_one.trans_le hL)) hfin
  change teichDistanceFT p p' ≤ (1 / 2 : ℝ) * Real.log K
  rw [ft_teichDistanceFT_eq]
  refine (csInf_le (ft_teichSet_bddBelow p p')
    ⟨A, B, F, rfl, rfl, hQ, hFhom, rfl⟩).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos hT) (by norm_num)

end Thurston
