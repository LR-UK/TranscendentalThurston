module

public import Thurston.Cylinder.PeriodicCylinder
public import Thurston.Cylinder.CylinderArea
public import Mathlib.Order.Zorn

@[expose] public section

/-! # Maximal extensions of centred flat cylinders -/

open Set Filter Topology LiZhongQC
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  {q : X → ℂ → ℂ} {c : ℝ → X} {ℓ : ℝ}

/-- The interval of transverse coordinates of a centred flat cylinder. -/
def CenteredCylinder.interval (D : CenteredCylinder q c ℓ) : Set ℝ :=
  Ioo (-D.leftWidth) D.rightWidth

/-- The image of the strip of a centred flat cylinder. -/
def CenteredCylinder.image (D : CenteredCylinder q c ℓ) : Set X :=
  D.F '' (Complex.im ⁻¹' D.interval)

/-- The strip coordinate of a vertical cylinder is natural for the negative differential. -/
theorem FlatCylChart.natural_neg_at {z : ℂ} (D : FlatCylChart q) (hz : z ∈ flatStrip D.w) :
    s26v_a_IsNatAt (-q) D.F z := by
  obtain ⟨hF, hA, hlaw⟩ := D.vert z hz
  refine ⟨hF, _, hA.differentiableAt.hasDerivAt, ?_⟩
  simpa only [Pi.neg_apply, neg_mul, neg_neg] using congrArg Neg.neg hlaw.self_of_nhds

/-- Recenter an existing flat cylinder on a vertical trajectory through a point of its image. -/
theorem FlatCylChart.exists_centered_on_trajectory (hq : IsHolQuadDiff q) (D : FlatCylChart q)
    {γ : C(ℝ, X)} (hγ : s26v_IsTraj (-q) γ) (h₀ : γ 0 ∈ D.F '' flatStrip D.w) :
    ∃ B : CenteredCylinder (-q) γ D.ℓ, B.image = D.F '' flatStrip D.w := by
  classical
  obtain ⟨z₀, hz₀, hzF⟩ := h₀
  have hline (t : ℝ) : z₀ + (t : ℂ) ∈ flatStrip D.w := flatStrip_add_real hz₀ t
  let γ' : C(ℝ, X) := ⟨fun t => D.F (z₀ + (t : ℂ)), continuous_iff_continuousAt.2 fun t =>
    (D.vert (z₀ + (t : ℂ)) (hline t)).1.comp (f := fun t : ℝ => z₀ + (t : ℂ)) (by fun_prop)⟩
  have hγ' : s26v_IsTraj (-q) γ' := fun t => by
    simpa only [γ', ContinuousMap.coe_mk, Complex.ofReal_one, one_mul] using
      (s26v_a_trajAt_of_natAt (σ := 1) (s := t) (w := z₀) (Or.inl rfl)
        (by simpa only [Complex.ofReal_one, one_mul] using D.natural_neg_at (hline t)))
  have hstart : γ' 0 = γ 0 := by
    change D.F (z₀ + ((0 : ℝ) : ℂ)) = γ 0
    simpa using hzF
  have hqv : IsHolQuadDiff (-q) := Submodule.neg_mem _ hq
  obtain ⟨σ, hσ, hsame⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ t : ℝ, D.F (z₀ + (σ : ℂ) * (t : ℂ)) = γ t := by
    rcases s26v_traj_unique hqv hγ' hγ hstart with h | h
    · exact ⟨1, Or.inl rfl, fun t => by simpa [γ'] using (h t).symm⟩
    · exact ⟨-1, Or.inr rfl, fun t => by simpa [γ'] using (h t).symm⟩
  let a := if σ = 1 then z₀.im else D.w - z₀.im
  let b := if σ = 1 then D.w - z₀.im else z₀.im
  have ha : 0 < a := by dsimp [a]; split <;> linarith [hz₀.1, hz₀.2]
  have hb : 0 < b := by dsimp [b]; split <;> linarith [hz₀.1, hz₀.2]
  let S : Set ℂ := Complex.im ⁻¹' Ioo (-a) b
  let T : ℂ → ℂ := fun z => z₀ + (σ : ℂ) * z
  have hTS (z : ℂ) : z ∈ S ↔ T z ∈ flatStrip D.w := by
    have h := hz₀
    rcases hσ with rfl | rfl
    · change (-a < z.im ∧ z.im < b) ↔
        (0 < (z₀ + (1 : ℂ) * z).im ∧ (z₀ + (1 : ℂ) * z).im < D.w)
      simp only [one_mul, Complex.add_im, a, b, if_pos rfl]
      constructor <;> intro hz <;> constructor <;> linarith [hz.1, hz.2]
    · change (-a < z.im ∧ z.im < b) ↔
        (0 < (z₀ + ((-1 : ℝ) : ℂ) * z).im ∧ (z₀ + ((-1 : ℝ) : ℂ) * z).im < D.w)
      simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, Complex.add_im, Complex.neg_im, a, b, show ¬ (-1 : ℝ) = 1 by norm_num,
        if_false]
      constructor <;> intro hz <;> constructor <;> linarith [hz.1, hz.2]
  let F : ℂ → X := fun z => if z ∈ S then D.F (T z) else γ 0
  have hSo : IsOpen S := isOpen_Ioo.preimage Complex.continuous_im
  have hσ2 : ((σ : ℂ)) ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hnat : ∀ z ∈ S, s26v_a_IsNatAt (-q) F z := fun z hz => by
    refine s26v_a_natAt_congr (s26v_a_natAt_affine hσ2 (D.natural_neg_at ((hTS z).1 hz))) ?_
    filter_upwards [hSo.mem_nhds hz] with u hu
    exact (if_pos hu).symm
  have hcentral (t : ℝ) : F t = γ t := by
    have ht : (t : ℂ) ∈ S := by
      change (t : ℂ).im ∈ Ioo (-a) b
      rw [Complex.ofReal_im]
      exact ⟨neg_lt_zero.mpr ha, hb⟩
    rw [show F t = D.F (T t) from if_pos ht]
    exact hsame t
  have hper : Function.Periodic F (D.ℓ : ℂ) := by
    intro z
    have hz' : z + (D.ℓ : ℂ) ∈ S ↔ z ∈ S := by simp [S]
    by_cases hz : z ∈ S
    · rw [show F (z + D.ℓ) = D.F (T (z + D.ℓ)) from if_pos (hz'.2 hz),
        show F z = D.F (T z) from if_pos hz]
      have hmem := (hTS z).1 hz
      rcases hσ with rfl | rfl
      · rw [show T (z + D.ℓ) = T z + D.ℓ by simp [T, add_assoc], D.per _ hmem]
      · have h := periodic_int_of_strip D.per (-1) _ hmem
        rw [show T (z + D.ℓ) = T z + ((-1 : ℤ) : ℂ) * D.ℓ by simp [T]; ring]
        exact h
    · simp only [F, if_neg hz, if_neg (fun h => hz (hz'.1 h))]
  have hinj (z z' : ℂ) (hz : z ∈ S) (hz' : z' ∈ S) (he : F z = F z') :
      ∃ n : ℤ, z' = z + n * D.ℓ := by
    obtain ⟨n, hn⟩ := D.inj (T z) ((hTS z).1 hz) (T z') ((hTS z').1 hz')
      (by simpa only [F, if_pos hz, if_pos hz'] using he)
    rcases hσ with rfl | rfl
    · refine ⟨n, ?_⟩
      simp only [T, Complex.ofReal_one, one_mul] at hn
      linear_combination hn
    · refine ⟨-n, ?_⟩
      simp only [T, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, Int.cast_neg] at hn ⊢
      linear_combination -hn
  refine ⟨⟨a, b, ha, hb, F, hnat, hcentral, hper, hinj⟩, ?_⟩
  change F '' S = D.F '' flatStrip D.w
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨T z, (hTS z).1 hz, (if_pos hz).symm⟩
  · rintro ⟨w, hw, rfl⟩
    let z := (σ : ℂ) * (w - z₀)
    have e : T z = w := by dsimp [T, z]; rw [← mul_assoc, ← pow_two, hσ2, one_mul]; ring
    have hz := (hTS z).2 (e ▸ hw)
    exact ⟨z, hz, (if_pos hz).trans (congrArg D.F e)⟩

/-- Centred cylinders around the same parametrised leaf have the same positive period. -/
theorem CenteredCylinder.period_eq {ℓ' : ℝ} (B : CenteredCylinder q c ℓ)
    (D : CenteredCylinder q c ℓ') (hℓ : 0 < ℓ) (hℓ' : 0 < ℓ') : ℓ = ℓ' := by
  have hle {u v : ℝ} (C : CenteredCylinder q c u) (E : CenteredCylinder q c v)
      (hu : 0 < u) (hv : 0 < v) : u ≤ v := by
    have hzero : (0 : ℝ) ∈ C.interval := ⟨neg_lt_zero.mpr C.left_pos, C.right_pos⟩
    have hper : c v = c 0 := by
      have hp := E.periodic.eq
      rw [E.central v, ← Complex.ofReal_zero, E.central 0] at hp
      exact hp
    have hF : C.F 0 = C.F (v : ℂ) := by
      rw [C.central v, hper, ← Complex.ofReal_zero, C.central 0]
    obtain ⟨m, hm⟩ := C.injective_mod_period 0 (v : ℂ)
      (by rw [Complex.zero_im]; exact hzero) (by rw [Complex.ofReal_im]; exact hzero) hF
    have hm' : v = (m : ℝ) * u := by
      have h := congrArg Complex.re hm
      simpa [Complex.mul_re] using h
    have hmpos : (0 : ℝ) < m :=
      pos_of_mul_pos_left (hm' ▸ hv) hu.le
    have hm1 : (1 : ℝ) ≤ m := by
      have : (0 : ℤ) < m := by exact_mod_cast hmpos
      exact_mod_cast (show (1 : ℤ) ≤ m from by omega)
    rw [hm']
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hm1 hu.le
  exact le_antisymm (hle B D hℓ hℓ') (hle D B hℓ' hℓ)

/-- Two centred developments with the same real trajectory agree wherever both are defined. -/
theorem CenteredCylinder.eq_of_mem_overlap (hq : IsHolQuadDiff q)
    (B D : CenteredCylinder q c ℓ) {z : ℂ} (hzB : z.im ∈ B.interval) (hzD : z.im ∈ D.interval) :
    B.F z = D.F z := by
  let O := Complex.im ⁻¹' (B.interval ∩ D.interval)
  have hOo : IsOpen O := (isOpen_Ioo.inter isOpen_Ioo).preimage Complex.continuous_im
  have hOconv : Convex ℝ O :=
    ((convex_Ioo _ _).inter (convex_Ioo _ _)).linear_preimage Complex.imLm
  have h0 : (0 : ℂ) ∈ O :=
    ⟨⟨neg_lt_zero.mpr B.left_pos, B.right_pos⟩, ⟨neg_lt_zero.mpr D.left_pos, D.right_pos⟩⟩
  have hT : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[≠] 0) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact fun h => hr (Complex.ofReal_injective (by simpa using h))
  have hfr : ∃ᶠ z in 𝓝[≠] (0 : ℂ), B.F z = D.F z :=
    hT.frequently (Eventually.of_forall fun t : ℝ => (B.central t).trans (D.central t).symm).frequently
  exact (s26v_a_natAt_eqOn hq hOo hOconv.isPreconnected
    (fun z hz => B.natural z hz.1) (fun z hz => D.natural z hz.2) h0 hfr) ⟨hzB, hzD⟩

/-- The imaginary strip coordinate descends continuously to the cylinder image. -/
theorem CenteredCylinder.exists_transverseCoord (hq : IsHolQuadDiff q)
    (B : CenteredCylinder q c ℓ) :
    ∃ H : X → ℝ, ContinuousOn H B.image ∧
      (∀ y ∈ B.image, H y ∈ B.interval) ∧
      ∀ z : ℂ, z.im ∈ B.interval → H (B.F z) = z.im := by
  let S : Set ℂ := Complex.im ⁻¹' B.interval
  have hSo : IsOpen S := isOpen_Ioo.preimage Complex.continuous_im
  let g := Function.invFunOn B.F S
  let H : X → ℝ := fun y => (g y).im
  have hH (z : ℂ) (hz : z ∈ S) : H (B.F z) = z.im := by
    have hmem : B.F z ∈ B.F '' S := mem_image_of_mem _ hz
    have hgs : g (B.F z) ∈ S := Function.invFunOn_mem hmem
    have hgf : B.F (g (B.F z)) = B.F z := Function.invFunOn_eq hmem
    obtain ⟨m, hm⟩ := B.injective_mod_period z (g (B.F z)) hz hgs hgf.symm
    change (g (B.F z)).im = z.im
    rw [hm, Complex.add_im, Complex.mul_im]
    simp
  refine ⟨H, ?_, fun y hy => Function.invFunOn_mem hy, hH⟩
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨r₀, hr₀, hr₀s⟩ := Metric.mem_nhds_iff.1 (hSo.mem_nhds hz)
  obtain ⟨r₁, hr₁, h₁⟩ := s26v_a_natAt_injOn hq hr₀ (fun w hw => B.natural w (hr₀s hw))
  let r := min r₀ r₁
  have hr : 0 < r := lt_min hr₀ hr₁
  have hBr : Metric.ball z r ⊆ S := (Metric.ball_subset_ball (min_le_left _ _)).trans hr₀s
  have hI : InjOn B.F (Metric.ball z r) := h₁.mono (Metric.ball_subset_ball (min_le_right _ _))
  have hFc : ContinuousOn B.F (Metric.ball z r) :=
    fun w hw => (B.natural w (hBr hw)).1.continuousWithinAt
  have hFo : IsOpen (B.F '' Metric.ball z r) :=
    Metric.isOpen_ball.image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ) hFc hI rfl
  have hnb := hFo.mem_nhds (mem_image_of_mem B.F (Metric.mem_ball_self hr))
  have hInv : ContinuousAt (Function.invFunOn B.F (Metric.ball z r)) (B.F z) :=
    ContinuousOn.continuousAt (continuousOn_invFunOn_of_injOn Metric.isOpen_ball hFc hI) hnb
  have hEq : (fun y => (Function.invFunOn B.F (Metric.ball z r) y).im) =ᶠ[𝓝 (B.F z)] H := by
    filter_upwards [hnb] with y hy
    obtain ⟨w, hw, rfl⟩ := hy
    rw [hI.leftInvOn_invFunOn hw, hH w (hBr hw)]
  exact ((Complex.continuous_im.continuousAt.comp hInv).congr hEq).continuousWithinAt

/-- Inclusion of images of centred cylinders implies inclusion of their transverse intervals. -/
theorem CenteredCylinder.interval_subset_of_image_subset (hq : IsHolQuadDiff q)
    (B D : CenteredCylinder q c ℓ) (hBD : B.image ⊆ D.image) : B.interval ⊆ D.interval := by
  obtain ⟨H, hH, hHr, hHz⟩ := D.exists_transverseCoord hq
  let R : ℝ → ℂ := fun t => (t : ℂ) * Complex.I
  have hRim (t : ℝ) : (R t).im = t := by simp [R, Complex.mul_im]
  have hRc : Continuous R := by fun_prop
  let g : ℝ → ℝ := H ∘ B.F ∘ R
  have htR (t : ℝ) (ht : t ∈ B.interval) : (R t).im ∈ B.interval := by rwa [hRim]
  have hRg : MapsTo (B.F ∘ R) B.interval D.image := fun t ht => hBD ⟨R t, htR t ht, rfl⟩
  have hgc : ContinuousOn g B.interval :=
    hH.comp (fun t ht =>
      ((B.natural (R t) (htR t ht)).1.comp (f := R) hRc.continuousAt).continuousWithinAt) hRg
  have hge : EqOn g id (B.interval ∩ D.interval) := by
    rintro t ⟨htB, htD⟩
    have ht1 : (R t).im ∈ B.interval := by rwa [hRim]
    have ht2 : (R t).im ∈ D.interval := by rwa [hRim]
    show H (B.F (R t)) = t
    rw [B.eq_of_mem_overlap hq D ht1 ht2, hHz _ ht2, hRim]
  have hl : B.leftWidth ≤ D.leftWidth := by
    by_contra! hl
    have hB : Icc (-D.leftWidth) 0 ⊆ B.interval := fun t ht =>
      ⟨(neg_lt_neg hl).trans_le ht.1, ht.2.trans_lt B.right_pos⟩
    have hD : Ioo (-D.leftWidth) 0 ⊆ D.interval := fun t ht =>
      ⟨ht.1, ht.2.trans D.right_pos⟩
    have hHe := (hge.mono (subset_inter (Ioo_subset_Icc_self.trans hB) hD)).of_subset_closure
      (hgc.mono hB) continuous_id.continuousOn Ioo_subset_Icc_self
      (by rw [closure_Ioo (neg_lt_zero.mpr D.left_pos).ne])
    have ht : (-D.leftWidth) ∈ Icc (-D.leftWidth) 0 :=
      left_mem_Icc.2 (neg_nonpos.mpr D.left_pos.le)
    have Ht : g (-D.leftWidth) ∈ D.interval := hHr _ (hRg (hB ht))
    rw [hHe ht] at Ht
    exact (lt_irrefl _ Ht.1)
  have hr : B.rightWidth ≤ D.rightWidth := by
    by_contra! hr
    have hB : Icc 0 D.rightWidth ⊆ B.interval := fun t ht =>
      ⟨(neg_lt_zero.mpr B.left_pos).trans_le ht.1, ht.2.trans_lt hr⟩
    have hD : Ioo 0 D.rightWidth ⊆ D.interval := fun t ht =>
      ⟨(neg_lt_zero.mpr D.left_pos).trans ht.1, ht.2⟩
    have hHe := (hge.mono (subset_inter (Ioo_subset_Icc_self.trans hB) hD)).of_subset_closure
      (hgc.mono hB) continuous_id.continuousOn Ioo_subset_Icc_self
      (by rw [closure_Ioo D.right_pos.ne])
    have ht : D.rightWidth ∈ Icc 0 D.rightWidth := right_mem_Icc.2 D.right_pos.le
    have Ht : g D.rightWidth ∈ D.interval := hHr _ (hRg (hB ht))
    rw [hHe ht] at Ht
    exact (lt_irrefl _ Ht.2)
  exact Ioo_subset_Ioo (neg_le_neg hl) hr

/-- Inclusion of coordinate intervals gives inclusion of the cylinder images. -/
theorem CenteredCylinder.image_subset_of_interval_subset (hq : IsHolQuadDiff q)
    {B D : CenteredCylinder q c ℓ} (hBD : B.interval ⊆ D.interval) : B.image ⊆ D.image := by
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨z, hBD hz, (B.eq_of_mem_overlap hq D hz (hBD hz)).symm⟩

/-- A uniformly bounded family of widths admits a maximal centred extension of any given
centred cylinder. The bound supplies finite endpoints for the union of a chain. -/
theorem CenteredCylinder.exists_maximal_extension (hq : IsHolQuadDiff q)
    (B : CenteredCylinder q c ℓ) {K : ℝ}
    (hK : ∀ D : CenteredCylinder q c ℓ, D.leftWidth + D.rightWidth ≤ K) :
    ∃ D : CenteredCylinder q c ℓ, B.interval ⊆ D.interval ∧
      ∀ D' : CenteredCylinder q c ℓ, D.interval ⊆ D'.interval → D'.interval ⊆ D.interval := by
  classical
  let S : Set (Set ℝ) := range (CenteredCylinder.interval (q := q) (c := c) (ℓ := ℓ))
  have hub : ∀ C ⊆ S, IsChain (· ⊆ ·) C → C.Nonempty → ∃ ub ∈ S, ∀ I ∈ C, I ⊆ ub := by
    intro C hCS hchain hC
    obtain ⟨I₀, hI₀⟩ := hC
    let i₀ : C := ⟨I₀, hI₀⟩
    have hchoose : ∀ i : C, ∃ D : CenteredCylinder q c ℓ, D.interval = (i : Set ℝ) :=
      fun i => hCS i.2
    choose D hD using hchoose
    let L := range fun i : C => (D i).leftWidth
    let R := range fun i : C => (D i).rightWidth
    have hL : BddAbove L := ⟨K, by
      rintro _ ⟨i, rfl⟩
      linarith [hK (D i), (D i).right_pos]⟩
    have hR : BddAbove R := ⟨K, by
      rintro _ ⟨i, rfl⟩
      linarith [hK (D i), (D i).left_pos]⟩
    let a := sSup L
    let b := sSup R
    have hleft (i : C) : (D i).leftWidth ≤ a := le_csSup hL ⟨i, rfl⟩
    have hright (i : C) : (D i).rightWidth ≤ b := le_csSup hR ⟨i, rfl⟩
    have ha : 0 < a := (D i₀).left_pos.trans_le (hleft i₀)
    have hb : 0 < b := (D i₀).right_pos.trans_le (hright i₀)
    have hin (i : C) : (D i).interval ⊆ Ioo (-a) b :=
      Ioo_subset_Ioo (neg_le_neg (hleft i)) (hright i)
    have hUnion (t : ℝ) (ht : t ∈ Ioo (-a) b) : ∃ i : C, t ∈ (D i).interval := by
      by_cases hp : 0 ≤ t
      · obtain ⟨_, ⟨i, rfl⟩, hi⟩ := exists_lt_of_lt_csSup (show R.Nonempty from ⟨_, i₀, rfl⟩) ht.2
        exact ⟨i, ⟨(neg_lt_zero.mpr (D i).left_pos).trans_le hp, hi⟩⟩
      · obtain ⟨_, ⟨i, rfl⟩, hi⟩ := exists_lt_of_lt_csSup (show L.Nonempty from ⟨_, i₀, rfl⟩)
          (show -t < a from by linarith [ht.1])
        exact ⟨i, ⟨by linarith, (lt_of_not_ge hp).trans (D i).right_pos⟩⟩
    let F : ℂ → X := fun z =>
      if h : ∃ i : C, z.im ∈ (D i).interval then (D (Classical.choose h)).F z else c 0
    have hF (i : C) {z : ℂ} (hz : z.im ∈ (D i).interval) : F z = (D i).F z := by
      have hex : ∃ j : C, z.im ∈ (D j).interval := ⟨i, hz⟩
      simpa only [F, dif_pos hex] using
        (D (Classical.choose hex)).eq_of_mem_overlap hq (D i) (Classical.choose_spec hex) hz
    refine ⟨Ioo (-a) b, ⟨⟨a, b, ha, hb, F, ?_, ?_, ?_, ?_⟩, rfl⟩, ?_⟩
    · intro z hz
      obtain ⟨i, hi⟩ := hUnion z.im hz
      refine s26v_a_natAt_congr ((D i).natural z hi) ?_
      have hop : IsOpen (Complex.im ⁻¹' (D i).interval) :=
        isOpen_Ioo.preimage Complex.continuous_im
      filter_upwards [hop.mem_nhds hi] with w hw
      exact (hF i hw).symm
    · intro t
      have ht : (t : ℂ).im ∈ (D i₀).interval := by
        rw [Complex.ofReal_im]
        exact ⟨neg_lt_zero.mpr (D i₀).left_pos, (D i₀).right_pos⟩
      exact (hF i₀ ht).trans ((D i₀).central t)
    · intro z
      have hm : (z + (ℓ : ℂ)).im = z.im := by simp
      by_cases hz : ∃ i : C, z.im ∈ (D i).interval
      · obtain ⟨i, hi⟩ := hz
        rw [hF i (hm.symm ▸ hi), hF i hi, (D i).periodic z]
      · have hz' : ¬ ∃ i : C, (z + (ℓ : ℂ)).im ∈ (D i).interval := by rwa [hm]
        simp only [F, dif_neg hz, dif_neg hz']
    · intro z z' hz hz' he
      obtain ⟨i, hi⟩ := hUnion z.im hz
      obtain ⟨j, hj⟩ := hUnion z'.im hz'
      rcases hchain.total i.2 j.2 with hij | hji
      · rw [← hD i, ← hD j] at hij
        exact (D j).injective_mod_period z z' (hij hi) hj
          ((hF j (hij hi)).symm.trans (he.trans (hF j hj)))
      · rw [← hD i, ← hD j] at hji
        exact (D i).injective_mod_period z z' hi (hji hj)
          ((hF i hi).symm.trans (he.trans (hF i (hji hj))))
    · intro I hI
      have hsub := hin ⟨I, hI⟩
      rw [hD] at hsub
      exact hsub
  obtain ⟨I, hBI, hI⟩ := zorn_subset_nonempty S hub B.interval ⟨B, rfl⟩
  obtain ⟨D, rfl⟩ := hI.1
  exact ⟨D, hBI, fun D' hsub => hI.2 ⟨D', rfl⟩ hsub⟩

/-- A finite-area flat surface supplies the width bound in the maximal-extension argument. -/
theorem CenteredCylinder.exists_maximal_extension_of_finite_area
    (hq : IsHolQuadDiff q) (hℓ : 0 < ℓ) (B : CenteredCylinder (-q) c ℓ)
    {x : ℕ → X} {P : ℕ → Set X} (hP : IsChartPartition X x P)
    (hfin : densityArea (flatDensity q univ) ≠ ⊤) :
    ∃ D : CenteredCylinder (-q) c ℓ, B.interval ⊆ D.interval ∧
      ∀ D' : CenteredCylinder (-q) c ℓ, D.interval ⊆ D'.interval → D'.interval ⊆ D.interval := by
  have hqv : IsHolQuadDiff (-q) := Submodule.neg_mem _ hq
  apply B.exists_maximal_extension hqv (K := (densityArea (flatDensity q univ)).toReal / ℓ)
  intro D
  simpa only [CenteredCylinder.toFlatCylChart] using
    (D.toFlatCylChart hq hℓ).width_le_of_finite_flat_area hq hP hfin

/-- Recentring the strip at height zero does not change the cylinder image. -/
theorem CenteredCylinder.toFlatCylChart_image_eq (hq : IsHolQuadDiff q) (hℓ : 0 < ℓ)
    (B : CenteredCylinder (-q) c ℓ) :
    let D := B.toFlatCylChart hq hℓ
    D.F '' flatStrip D.w = B.image := by
  intro D
  change (fun z : ℂ => B.F (z - (B.leftWidth : ℂ) * Complex.I)) ''
    flatStrip (B.leftWidth + B.rightWidth) = B.image
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨z - (B.leftWidth : ℂ) * Complex.I, ?_, rfl⟩
    change (z - (B.leftWidth : ℂ) * Complex.I).im ∈ B.interval
    have h : 0 < z.im ∧ z.im < B.leftWidth + B.rightWidth := hz
    simp only [interval, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero]
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨z + (B.leftWidth : ℂ) * Complex.I, ?_, ?_⟩
    · have h : -B.leftWidth < z.im ∧ z.im < B.rightWidth := hz
      change 0 < (z + (B.leftWidth : ℂ) * Complex.I).im ∧
        (z + (B.leftWidth : ℂ) * Complex.I).im < B.leftWidth + B.rightWidth
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero]
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    · change B.F (z + (B.leftWidth : ℂ) * Complex.I - (B.leftWidth : ℂ) * Complex.I) = B.F z
      rw [add_sub_cancel_right]

/-- On a finite-area surface a periodic vertical trajectory lies in a maximal vertical cylinder. -/
theorem exists_maximal_flatCylinder_of_periodic_traj (hq : IsHolQuadDiff q)
    {γ : C(ℝ, X)} (hγ : s26v_IsTraj (-q) γ) {d : ℝ} (hd : d ≠ 0)
    (hper : Function.Periodic γ d)
    {x : ℕ → X} {P : ℕ → Set X} (hP : IsChartPartition X x P)
    (hfin : densityArea (flatDensity q univ) ≠ ⊤) :
    ∃ D : FlatCylChart q, range γ ⊆ D.F '' flatStrip D.w ∧
      ∀ D' : FlatCylChart q, D.F '' flatStrip D.w ⊆ D'.F '' flatStrip D'.w →
        D'.F '' flatStrip D'.w ⊆ D.F '' flatStrip D.w := by
  have hqv : IsHolQuadDiff (-q) := Submodule.neg_mem _ hq
  obtain ⟨p, hp, B, -⟩ := exists_symmetric_centeredCylinder hqv hγ hd hper
  obtain ⟨C, -, hmax⟩ := B.exists_maximal_extension_of_finite_area hq hp hP hfin
  refine ⟨C.toFlatCylChart hq hp, ?_, fun D' hsub => ?_⟩
  · rw [C.toFlatCylChart_image_eq hq hp]
    rintro _ ⟨t, rfl⟩
    refine ⟨(t : ℂ), ?_, C.central t⟩
    change (t : ℂ).im ∈ C.interval
    rw [Complex.ofReal_im]
    exact ⟨neg_lt_zero.mpr C.left_pos, C.right_pos⟩
  · rw [C.toFlatCylChart_image_eq hq hp] at hsub ⊢
    have h₀ : γ 0 ∈ C.image := by
      refine ⟨((0 : ℝ) : ℂ), ?_, C.central 0⟩
      change ((0 : ℝ) : ℂ).im ∈ C.interval
      rw [Complex.ofReal_im]
      exact ⟨neg_lt_zero.mpr C.left_pos, C.right_pos⟩
    obtain ⟨C', hC'⟩ := D'.exists_centered_on_trajectory hq hγ (hsub h₀)
    have heq := C.period_eq C' hp D'.hℓ
    let E : CenteredCylinder (-q) γ p :=
      ⟨C'.leftWidth, C'.rightWidth, C'.left_pos, C'.right_pos, C'.F, C'.natural, C'.central,
        by rw [heq]; exact C'.periodic, by rw [heq]; exact C'.injective_mod_period⟩
    have hE : E.image = D'.F '' flatStrip D'.w := hC'
    rw [← hE] at hsub ⊢
    exact CenteredCylinder.image_subset_of_interval_subset hqv
      (hmax E (C.interval_subset_of_image_subset hqv E hsub))

end Thurston
