module

public import Thurston.Cylinder.DensityAlgebra

@[expose] public section

/-! # The dyadic flow density (Stage 5.2, step 3c)

The 3c auxiliary density for one transversal. For each `j`, take the glued flow map `F_j` on `O_j`
for time `T_j = 2^{j+1}` (`exists_flowMap`) and set
`ρ_aux = ⨆_j 2^{-j} · 1_{F_j(O_j)} |q|^{1/2}`.

* `volume_rect`: `vol((a, b) × i(c, d)) = (b - a)(d - c)`.
* `natAt_mdifferentiable_unit`: a natural map is holomorphic with `|q| |(φ ∘ G)'|² = 1`.
* `isOpen_image_natAt`: natural maps are open.
* `dyadicDensity`, `le_dyadicDensity`: `⨆_j 2^{-j} 1_{W_j} |q|^{1/2}` dominates `2^{-j}|q|^{1/2}` on `W_j`.
* `exists_dyadic_density`: for the open sets `W_j = F_j(O_j)`, `ρ_aux = dyadicDensity q W` is a
  density of area `≤ 16 ρ₀`, and every bi-infinite trajectory through a good transversal point
  stays in `W_j` for `|t| < 2^{j+1}`.

Following such a trajectory over `[2^j, 2^{j+1}]` therefore costs at least one, once density
lengths of curves are available.
-/

open Set Filter Topology MeasureTheory Metric Function LiZhongQC Complex
open scoped ENNReal Manifold ContDiff

noncomputable section

namespace Thurston

/-- The volume of an open rectangle. -/
theorem volume_rect {a b c d : ℝ} :
    volume (rect a b c d) = ENNReal.ofReal (b - a) * ENNReal.ofReal (d - c) := by
  have e : rect a b c d = measurableEquivRealProd ⁻¹' (Ioo a b ×ˢ Ioo c d) := by
    ext u; simp [rect]
  rw [e, volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]

universe u

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- A natural map is holomorphic, with `|q| · |(φ_y ∘ G)'|² = 1` in every chart. -/
theorem natAt_mdifferentiable_unit {q : Y → ℂ → ℂ} (hq : IsHolQuadDiff q) {G : ℂ → Y} {u : ℂ}
    (hG : s26v_a_IsNatAt q G u) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G u ∧ ∀ y : Y, G u ∈ (chartAt ℂ y).source →
      ‖q y (chartComp G y u)‖ * ‖deriv (chartComp G y) u‖ ^ 2 = 1 := by
  refine ⟨?_, fun y hy => ?_⟩
  · have hd := s26v_a_natAt_differentiableAt hq hG (G u) (mem_chart_source ℂ (G u))
    refine mdifferentiableAt_of_differentiableAt_localExpr hG.1 ?_
    simpa [localExpr, Function.comp_def] using hd
  · obtain ⟨v, hv, hqv⟩ := s26v_a_natAt_chart hq hG y hy
    have hdv : deriv (chartComp G y) u = v := hv.deriv
    rw [hdv]
    have h := congrArg norm hqv
    rw [norm_mul, norm_pow, norm_one] at h
    exact h

/-- The swept density of a natural map on an open set is a density. -/
theorem isDensityFamily_flatDensity_natAt {q : Y → ℂ → ℂ} (hq : IsHolQuadDiff q) {G : ℂ → Y}
    {O : Set ℂ} (hO : IsOpen O) (hnat : ∀ u ∈ O, s26v_a_IsNatAt q G u) :
    IsDensityFamily (flatDensity q (G '' O)) := by
  refine isDensityFamily_flatDensity hq
    (measurableSet_chartTrace_image hO subset_rfl hO.measurableSet
      (fun u hu => (natAt_mdifferentiable_unit hq (hnat u hu)).1) fun u hu y hy h0 => ?_)
  have := (natAt_mdifferentiable_unit hq (hnat u hu)).2 y hy
  rw [h0, norm_zero] at this
  norm_num at this

/-- **Natural maps are open**: the image of an open set under a natural map is open (inverse
function theorem in a chart, since `q v² = 1` forces `v ≠ 0`). -/
theorem isOpen_image_natAt {q : Y → ℂ → ℂ} (hq : IsHolQuadDiff q) {G : ℂ → Y} {O : Set ℂ}
    (hO : IsOpen O) (hnat : ∀ u ∈ O, s26v_a_IsNatAt q G u) : IsOpen (G '' O) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨u, hu, rfl⟩
  set y := G u with hy
  have hys : y ∈ (chartAt ℂ y).source := mem_chart_source ℂ y
  have hGc : ContinuousOn G O := fun w hw => (hnat w hw).1.continuousWithinAt
  set D := O ∩ G ⁻¹' (chartAt ℂ y).source with hD
  have hDo : IsOpen D := hGc.isOpen_inter_preimage hO (chartAt ℂ y).open_source
  have huD : u ∈ D := ⟨hu, hys⟩
  have hdiff : DifferentiableOn ℂ (chartComp G y) D := fun w hw =>
    (s26v_a_natAt_differentiableAt hq (hnat w hw.1) y hw.2).differentiableWithinAt
  have hne : deriv (chartComp G y) u ≠ 0 := by
    intro h0
    have := (natAt_mdifferentiable_unit hq (hnat u hu)).2 y hys
    rw [h0, norm_zero] at this
    norm_num at this
  have hmap := ((hdiff.analyticAt (hDo.mem_nhds huD)).hasStrictDerivAt).map_nhds_eq hne
  have h1 : chartComp G y '' D ∈ 𝓝 (chartAt ℂ y y) := by
    have : chartComp G y '' D ∈ 𝓝 (chartComp G y u) := by
      rw [← hmap]; exact image_mem_map (hDo.mem_nhds huD)
    exact this
  have h2 : (chartAt ℂ y) ⁻¹' (chartComp G y '' D) ∩ (chartAt ℂ y).source ∈ 𝓝 y :=
    inter_mem ((chartAt ℂ y).continuousAt hys h1) ((chartAt ℂ y).open_source.mem_nhds hys)
  refine mem_of_superset h2 ?_
  rintro p ⟨⟨w, hw, hwp⟩, hp⟩
  exact ⟨w, hw.1, (chartAt ℂ y).injOn hw.2 hp hwp⟩

/-- The dyadic area arithmetic: `4^{-j} · (2 · 2^{j+1}) · (2ρ₀) = 8ρ₀ · 2^{-j}`. -/
theorem dyadic_term (ρ₀ : ℝ) (j : ℕ) :
    (((2 : ℝ≥0∞) ^ j)⁻¹) ^ 2 *
        (ENNReal.ofReal ((2 : ℝ) ^ (j + 1) - -(2 : ℝ) ^ (j + 1)) * ENNReal.ofReal (ρ₀ - -ρ₀)) =
      ENNReal.ofReal (8 * ρ₀) * (2⁻¹) ^ j := by
  have h1 : ENNReal.ofReal ((2 : ℝ) ^ (j + 1) - -(2 : ℝ) ^ (j + 1)) = 4 * (2 : ℝ≥0∞) ^ j := by
    rw [show (2 : ℝ) ^ (j + 1) - -(2 : ℝ) ^ (j + 1) = 4 * 2 ^ j by ring,
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by norm_num)]
    norm_num
  have h2 : ENNReal.ofReal (ρ₀ - -ρ₀) = 2 * ENNReal.ofReal ρ₀ := by
    rw [show ρ₀ - -ρ₀ = 2 * ρ₀ by ring, ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have h3 : ENNReal.ofReal (8 * ρ₀) = 8 * ENNReal.ofReal ρ₀ := by
    rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
  have hne : (2 : ℝ≥0∞) ^ j ≠ 0 := pow_ne_zero _ two_ne_zero
  have hnt : (2 : ℝ≥0∞) ^ j ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  have hcancel : ((2 : ℝ≥0∞) ^ j)⁻¹ * (2 : ℝ≥0∞) ^ j = 1 := ENNReal.inv_mul_cancel hne hnt
  rw [h1, h2, h3, ENNReal.inv_pow]
  calc ((2 : ℝ≥0∞)⁻¹ ^ j) ^ 2 * (4 * 2 ^ j * (2 * ENNReal.ofReal ρ₀))
      = 8 * ENNReal.ofReal ρ₀ * 2⁻¹ ^ j * ((2⁻¹ ^ j) * 2 ^ j) := by ring
    _ = 8 * ENNReal.ofReal ρ₀ * 2⁻¹ ^ j := by
        rw [← ENNReal.inv_pow, hcancel, mul_one]

variable [T2Space Y]

/-- The dyadic density `⨆_j 2^{-j} 1_{W_j} |q|^{1/2}` of a sequence of sets. -/
def dyadicDensity (q : Y → ℂ → ℂ) (W : ℕ → Set Y) : Y → ℂ → ℝ≥0∞ := fun x z =>
  ⨆ j, ((2 : ℝ≥0∞) ^ j)⁻¹ * flatDensity q (W j) x z

omit [IsManifold 𝓘(ℂ) ω Y] [T2Space Y] in
/-- The dyadic density dominates `2^{-j} |q|^{1/2}` on `W_j`. -/
theorem le_dyadicDensity (q : Y → ℂ → ℂ) (W : ℕ → Set Y) {j : ℕ} {x : Y} {z : ℂ}
    (hz : z ∈ (chartAt ℂ x).target) (hzW : (chartAt ℂ x).symm z ∈ W j) :
    ((2 : ℝ≥0∞) ^ j)⁻¹ * ENNReal.ofReal (Real.sqrt ‖q x z‖) ≤ dyadicDensity q W x z := by
  refine le_trans (le_of_eq ?_) (le_iSup (fun j => ((2 : ℝ≥0∞) ^ j)⁻¹ * flatDensity q (W j) x z) j)
  simp only [flatDensity]
  rw [indicator_of_mem (show z ∈ {z | z ∈ (chartAt ℂ x).target ∧
    (chartAt ℂ x).symm z ∈ W j} from ⟨hz, hzW⟩)]

/-- **The dyadic flow density of a transversal (step 3c).** For a natural map `G₀` through the
transversal `|y| < ρ₀`, there are open sets `W_j` such that
* `ρ_aux = ⨆_j 2^{-j} 1_{W_j} |q|^{1/2}` (`dyadicDensity`) is a density of area `≤ 16 ρ₀`;
* every bi-infinite trajectory through a good transversal point `G₀(iy)` stays in `W_j` for
  `|t| < 2^{j+1}`. -/
theorem exists_dyadic_density {q : Y → ℂ → ℂ} (hq : IsHolQuadDiff q) {G₀ : ℂ → Y} {δ ρ₀ : ℝ}
    (hδ : 0 < δ) (hG₀ : ∀ u ∈ rect (-δ) δ (-ρ₀) ρ₀, s26v_a_IsNatAt q G₀ u)
    (hP : ∃ (x : ℕ → Y) (P : ℕ → Set Y), IsChartPartition Y x P) :
    ∃ W : ℕ → Set Y, (∀ j, IsOpen (W j)) ∧ IsDensityFamily (dyadicDensity q W) ∧
      densityArea (dyadicDensity q W) ≤ ENNReal.ofReal (16 * ρ₀) ∧
      ∀ j : ℕ, ∀ y : ℝ, |y| < ρ₀ → G₀ (y * I) ∉ s26v_E q → ∀ c : C(ℝ, Y), s26v_IsTraj q c →
        c 0 = G₀ (y * I) → ∀ t ∈ Ioo (-(2 : ℝ) ^ (j + 1)) ((2 : ℝ) ^ (j + 1)), c t ∈ W j := by
  have hflow := fun j : ℕ => exists_flowMap hq hδ hG₀ (T := (2 : ℝ) ^ (j + 1)) (by positivity)
  choose F O hO hOsub hnat hcov using hflow
  set ρj : ℕ → Y → ℂ → ℝ≥0∞ := fun j => flatDensity q (F j '' O j) with hρj
  have hρjd : ∀ j, IsDensityFamily (ρj j) := fun j =>
    isDensityFamily_flatDensity_natAt hq (hO j) (hnat j)
  refine ⟨fun j => F j '' O j, fun j => isOpen_image_natAt hq (hO j) (hnat j),
    isDensityFamily_iSup fun j => (hρjd j).const_mul _, ?_, fun j => ?_⟩
  · obtain ⟨x, P, hP'⟩ := hP
    calc densityArea (fun x z => ⨆ j, ((2 : ℝ≥0∞) ^ j)⁻¹ * ρj j x z)
        ≤ ∑' j, densityArea (fun x z => ((2 : ℝ≥0∞) ^ j)⁻¹ * ρj j x z) :=
          densityArea_iSup_le fun j => (hρjd j).const_mul _
      _ = ∑' j, (((2 : ℝ≥0∞) ^ j)⁻¹) ^ 2 * densityArea (ρj j) :=
          tsum_congr fun j => densityArea_const_mul_le (hρjd j) _ ⟨x, P, hP'⟩
      _ ≤ ∑' j : ℕ, (((2 : ℝ≥0∞) ^ j)⁻¹) ^ 2 *
            volume (rect (-(2 : ℝ) ^ (j + 1)) ((2 : ℝ) ^ (j + 1)) (-ρ₀) ρ₀) := by
          refine tsum_le_tsum fun j => ?_
          gcongr
          exact (densityArea_flatDensity_natAt_le hq hP' (hO j) subset_rfl (hO j).measurableSet
            (hnat j)).trans (measure_mono (hOsub j))
      _ = ∑' j : ℕ, ENNReal.ofReal (8 * ρ₀) * (2⁻¹) ^ j :=
          tsum_congr fun j => by rw [volume_rect, dyadic_term]
      _ = ENNReal.ofReal (16 * ρ₀) := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
          by_cases hρ : 0 ≤ ρ₀
          · rw [show (16 : ℝ) * ρ₀ = 8 * ρ₀ * 2 by ring,
              ENNReal.ofReal_mul (p := 8 * ρ₀) (q := 2) (by positivity), ENNReal.ofReal_ofNat]
          · push Not at hρ
            rw [ENNReal.ofReal_of_nonpos (by linarith), ENNReal.ofReal_of_nonpos (by linarith),
              zero_mul]
  · intro y hy hyE c hc hc0 t ht
    obtain ⟨σ, -, hσ⟩ := hcov j y hy hyE c hc hc0
    obtain ⟨hmem, hct⟩ := hσ t ht
    exact ⟨_, hmem, hct.symm⟩

omit [T2Space Y] in
/-- **Combining countably many densities with small total area.** For densities of finite area,
positive weights `c_k ≤ 1` make `⨆ c_k ρ_k` a density of area `≤ η`. For the 3c densities of
countably many transversals (centres of a countable cover by regular rectangles), this gives total
auxiliary area `≤ η`. -/
theorem exists_weights_iSup_area_le {ρ : ℕ → Y → ℂ → ℝ≥0∞} (hρ : ∀ k, IsDensityFamily (ρ k))
    (hA : ∀ k, densityArea (ρ k) ≠ ⊤)
    (hP : ∃ (x : ℕ → Y) (P : ℕ → Set Y), IsChartPartition Y x P) {η : ℝ≥0∞} (hη : η ≠ 0) :
    ∃ c : ℕ → ℝ≥0∞, (∀ k, c k ≠ 0) ∧ (∀ k, c k ≤ 1) ∧
      IsDensityFamily (fun x z => ⨆ k, c k * ρ k x z) ∧
      densityArea (fun x z => ⨆ k, c k * ρ k x z) ≤ η := by
  set a : ℕ → ℝ≥0∞ := fun k => densityArea (ρ k) + 1 with ha
  have ha0 : ∀ k, a k ≠ 0 := fun k => by simp [ha]
  have hat : ∀ k, a k ≠ ⊤ := fun k => by simp [ha, hA k]
  set c : ℕ → ℝ≥0∞ := fun k => min 1 (η * 2⁻¹ ^ (k + 1) / a k) with hc
  have hc1 : ∀ k, c k ≤ 1 := fun k => min_le_left _ _
  have hc0 : ∀ k, c k ≠ 0 := fun k => by
    simp only [hc, ne_eq, min_eq_iff, one_ne_zero, false_and, false_or, not_and]
    intro h
    exfalso
    have : η * 2⁻¹ ^ (k + 1) / a k ≠ 0 :=
      ENNReal.div_ne_zero.2 ⟨mul_ne_zero hη (pow_ne_zero _ (ENNReal.inv_ne_zero.2
        ENNReal.ofNat_ne_top)), hat k⟩
    exact this h
  refine ⟨c, hc0, hc1, isDensityFamily_iSup fun k => (hρ k).const_mul _, ?_⟩
  calc densityArea (fun x z => ⨆ k, c k * ρ k x z)
      ≤ ∑' k, densityArea (fun x z => c k * ρ k x z) :=
        densityArea_iSup_le fun k => (hρ k).const_mul _
    _ = ∑' k, c k ^ 2 * densityArea (ρ k) :=
        tsum_congr fun k => densityArea_const_mul_le (hρ k) _ hP
    _ ≤ ∑' k : ℕ, η * 2⁻¹ ^ (k + 1) := by
        refine tsum_le_tsum fun k => ?_
        calc c k ^ 2 * densityArea (ρ k) ≤ c k * densityArea (ρ k) := by
              gcongr
              calc c k ^ 2 = c k * c k := sq _
                _ ≤ c k * 1 := by gcongr; exact hc1 k
                _ = c k := mul_one _
          _ ≤ η * 2⁻¹ ^ (k + 1) / a k * a k := by
              gcongr
              · exact min_le_right _ _
              · exact le_add_right le_rfl
          _ = η * 2⁻¹ ^ (k + 1) := ENNReal.div_mul_cancel (ha0 k) (hat k)
    _ = η := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two,
          inv_inv, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]

omit [T2Space Y] in
/-- **Countably many transversals cover the regular locus.** On a second countable surface, there
are countably many natural maps `G_k`, each natural on a square `(-r_k, r_k)²`, whose images of
these squares cover every regular point of `q`. Their central transversals carry the dyadic
densities of 3c. -/
theorem exists_countable_transversals [SecondCountableTopology Y] [Nonempty Y]
    {q : Y → ℂ → ℂ} (hq : IsHolQuadDiff q) :
    ∃ (T : Set Y) (G : Y → ℂ → Y) (r : Y → ℝ), T.Countable ∧
      (∀ k ∈ T, 0 < r k ∧ ∀ u ∈ rect (-r k) (r k) (-r k) (r k), s26v_a_IsNatAt q (G k) u) ∧
      ∀ p : Y, q p (chartAt ℂ p p) ≠ 0 → ∃ k ∈ T, p ∈ G k '' rect (-r k) (r k) (-r k) (r k) := by
  classical
  have hloc : ∀ p : Y, q p (chartAt ℂ p p) ≠ 0 → ∃ (G : ℂ → Y) (r : ℝ), 0 < r ∧
      (∀ u ∈ rect (-r) r (-r) r, s26v_a_IsNatAt q G u) ∧ p ∈ G '' rect (-r) r (-r) r := by
    intro p hp
    obtain ⟨B, Z, ρ, hpB, -, hρ, hB, himg⟩ := exists_ball_flowBox hq hp (univ_mem : univ ∈ 𝓝 p)
    refine ⟨fun u => invFunOn Z B (Z p + u), ρ / 2, by positivity, fun u hu => ?_, 0, ?_, ?_⟩
    · have hball : Z p + u ∈ Z '' B := by
        rw [himg, mem_ball, dist_eq_norm, add_sub_cancel_left]
        have h1 := Complex.norm_le_abs_re_add_abs_im u
        have h2 := abs_lt.2 hu.1
        have h3 := abs_lt.2 hu.2
        linarith
      have h := s26v_a_natAt_flowBox_inv hq hB hball
      have h' := s26v_a_natAt_affine (a := Z p) (σ := 1) (u := u) (by norm_num) (by simpa using h)
      simpa using h'
    · refine ⟨?_, ?_⟩ <;> simp [hρ]
    · show invFunOn Z B (Z p + 0) = p
      rw [add_zero]
      exact hB.2.2.1 (invFunOn_mem ⟨p, hpB, rfl⟩) hpB (invFunOn_eq ⟨p, hpB, rfl⟩)
  choose! G r hr hnat hmem using hloc
  set R : {p : Y // q p (chartAt ℂ p p) ≠ 0} → Set Y := fun p =>
    G p.1 '' rect (-r p.1) (r p.1) (-r p.1) (r p.1) with hR
  have hRo : ∀ p, IsOpen (R p) := fun p =>
    s26v_a_natAt_isOpen_image hq (isOpen_rect _ _ _ _) (hnat p.1 p.2)
  obtain ⟨T', hT'c, hT'⟩ := TopologicalSpace.isOpen_iUnion_countable R hRo
  refine ⟨Subtype.val '' T', G, r, hT'c.image _, ?_, ?_⟩
  · rintro _ ⟨k, -, rfl⟩
    exact ⟨hr k.1 k.2, hnat k.1 k.2⟩
  · intro p hp
    have : p ∈ ⋃ k, R k := mem_iUnion.2 ⟨⟨p, hp⟩, hmem p hp⟩
    rw [← hT'] at this
    obtain ⟨k, hk, hpk⟩ := mem_iUnion₂.1 this
    exact ⟨k.1, ⟨k, hk, rfl⟩, hpk⟩

end Thurston
