module

public import Thurston.Cylinder.SurfaceDensity

@[expose] public section

/-! # Swept areas (Stage 5.2, step 3c, first part)

In 3c, a horizontal interval `I` is flowed vertically for times `|s| < T`, and the swept set has
flat area at most `2T|I|`. In natural coordinates the flow is a holomorphic map from a rectangle
with `|q| · |Jac| = 1`, but it need not be injective, since a trajectory may return to `I`. This
file proves the planar input.

* `lintegral_image_le_of_deriv_ne_zero`: for `G` holomorphic with `G' ≠ 0` on an open set `O`
  containing the measurable set `s`, and any weight `f`,
  `∫_{G(s)} f ≤ ∫_s |G'|² · f ∘ G`. No injectivity is needed. The proof cuts `s` into countably
  many disjoint measurable pieces on which `G` is injective (local injectivity, Lindelöf,
  `disjointed`) and uses the injective change of variables on each piece.
-/

open Set Filter Topology MeasureTheory Metric Function
open scoped ENNReal

noncomputable section

namespace Thurston

/-- Weighted area change of variables for an injective holomorphic map. -/
theorem lintegral_image_eq_of_holomorphic_injOn {G : ℂ → ℂ} {s : Set ℂ}
    (hs : MeasurableSet s) (hG : ∀ u ∈ s, DifferentiableAt ℂ G u)
    (hinj : InjOn G s) (f : ℂ → ℝ≥0∞) :
    ∫⁻ z in G '' s, f z = ∫⁻ u in s, ‖deriv G u‖ₑ ^ 2 * f (G u) := by
  have hd : ∀ u ∈ s, HasFDerivWithinAt G (fderiv ℝ G u) (s) u := fun u hu =>
    ((hG u hu).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs hd hinj]
  refine setLIntegral_congr_fun hs fun u hu => ?_
  have hdu := hG u hu
  have hdet : (fderiv ℝ G u).det = ‖deriv G u‖ ^ 2 := by
    have e := LiZhongQC.det_fderiv_eq_jacobian (hdu.restrictScalars ℝ)
    rw [show (fderiv ℝ G u).det = LinearMap.det (fderiv ℝ G u : ℂ →ₗ[ℝ] ℂ) from rfl, e,
      LiZhongQC.jacobian, LiZhongQC.dz_eq_deriv hdu,
      (LiZhongQC.cauchyRiemann_iff.1 hdu).2, norm_zero]
    ring
  rw [hdet, abs_of_nonneg (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- **Weighted area of an image, without injectivity.** -/
theorem lintegral_image_le_of_deriv_ne_zero {G : ℂ → ℂ} {O s : Set ℂ} (hO : IsOpen O)
    (hsO : s ⊆ O) (hs : MeasurableSet s)
    (hG : ∀ u ∈ O, DifferentiableAt ℂ G u ∧ deriv G u ≠ 0) (f : ℂ → ℝ≥0∞) :
    ∫⁻ z in G '' s, f z ≤ ∫⁻ u in s, ‖deriv G u‖ₑ ^ 2 * f (G u) := by
  classical
  -- local injectivity on balls inside `O`
  have hloc : ∀ u ∈ O, ∃ r > 0, ball u r ⊆ O ∧ InjOn G (ball u r) := by
    intro u hu
    have hGO : DifferentiableOn ℂ G O := fun v hv => (hG v hv).1.differentiableWithinAt
    obtain ⟨V, hV, hinj⟩ := (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero
      (hGO.analyticAt (hO.mem_nhds hu))).2 (hG u hu).2
    obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hV (hO.mem_nhds hu))
    exact ⟨r, hr, fun v hv => (hrV hv).2, hinj.mono fun v hv => (hrV hv).1⟩
  choose! r hr hrO hrinj using hloc
  by_cases hOe : O = ∅
  · have : s = ∅ := eq_empty_of_subset hsO hOe
    simp [this]
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun u : O => ball (u : ℂ) (r u)) fun _ => isOpen_ball
  have hTne : T.Nonempty := by
    obtain ⟨u, hu⟩ := Set.nonempty_iff_ne_empty.2 hOe
    have : (u : ℂ) ∈ ⋃ v : O, ball (v : ℂ) (r v) :=
      mem_iUnion.2 ⟨⟨u, hu⟩, mem_ball_self (hr u hu)⟩
    rw [← hTU] at this
    obtain ⟨v, hv, -⟩ := mem_iUnion₂.1 this
    exact ⟨v, hv⟩
  obtain ⟨b, hb⟩ := hTc.exists_eq_range hTne
  set B : ℕ → Set ℂ := fun n => ball ((b n : O) : ℂ) (r (b n)) with hB
  have hcovO : O ⊆ ⋃ n, B n := by
    intro u hu
    have : u ∈ ⋃ v : O, ball (v : ℂ) (r v) := mem_iUnion.2 ⟨⟨u, hu⟩, mem_ball_self (hr u hu)⟩
    rw [← hTU, hb] at this
    obtain ⟨v, ⟨n, rfl⟩, hv⟩ := mem_iUnion₂.1 this
    exact mem_iUnion.2 ⟨n, hv⟩
  set A : ℕ → Set ℂ := fun n => s ∩ disjointed B n with hA
  have hAm : ∀ n, MeasurableSet (A n) := fun n =>
    hs.inter (MeasurableSet.disjointed (fun _ => measurableSet_ball) n)
  have hAd : Pairwise (Disjoint on A) := fun m n hmn =>
    Disjoint.mono inter_subset_right inter_subset_right (disjoint_disjointed B hmn)
  have hAcov : s = ⋃ n, A n := by
    rw [hA, ← inter_iUnion, iUnion_disjointed]
    exact (inter_eq_left.2 (hsO.trans hcovO)).symm
  have hAB : ∀ n, A n ⊆ B n := fun n => inter_subset_right.trans (disjointed_subset B n)
  have hAinj : ∀ n, InjOn G (A n) := fun n =>
    (hrinj _ (b n).2).mono (hAB n)
  -- the injective change of variables on each piece
  have hpiece : ∀ n, ∫⁻ z in G '' A n, f z = ∫⁻ u in A n, ‖deriv G u‖ₑ ^ 2 * f (G u) := by
    intro n
    exact lintegral_image_eq_of_holomorphic_injOn (hAm n)
      (fun u hu => (hG u (hsO (inter_subset_left hu))).1) (hAinj n) f
  calc ∫⁻ z in G '' s, f z = ∫⁻ z in ⋃ n, G '' A n, f z := by rw [hAcov, image_iUnion]
    _ ≤ ∑' n, ∫⁻ z in G '' A n, f z := lintegral_iUnion_le _ _
    _ = ∑' n, ∫⁻ u in A n, ‖deriv G u‖ₑ ^ 2 * f (G u) := tsum_congr hpiece
    _ = ∫⁻ u in ⋃ n, A n, ‖deriv G u‖ₑ ^ 2 * f (G u) := (lintegral_iUnion hAm hAd _).symm
    _ = ∫⁻ u in s, ‖deriv G u‖ₑ ^ 2 * f (G u) := by rw [← hAcov]

/-- **Injective pieces.** A measurable `s` inside an open set where `G` is holomorphic with `G' ≠ 0`
is a countable disjoint union of measurable pieces on each of which `G` is injective. -/
theorem exists_injOn_pieces {G : ℂ → ℂ} {O s : Set ℂ} (hO : IsOpen O) (hsO : s ⊆ O)
    (hs : MeasurableSet s) (hG : ∀ u ∈ O, DifferentiableAt ℂ G u ∧ deriv G u ≠ 0) :
    ∃ A : ℕ → Set ℂ, (∀ n, MeasurableSet (A n)) ∧ Pairwise (Disjoint on A) ∧ s = ⋃ n, A n ∧
      ∀ n, InjOn G (A n) := by
  classical
  have hloc : ∀ u ∈ O, ∃ r > 0, ball u r ⊆ O ∧ InjOn G (ball u r) := by
    intro u hu
    have hGO : DifferentiableOn ℂ G O := fun v hv => (hG v hv).1.differentiableWithinAt
    obtain ⟨V, hV, hinj⟩ := (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero
      (hGO.analyticAt (hO.mem_nhds hu))).2 (hG u hu).2
    obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hV (hO.mem_nhds hu))
    exact ⟨r, hr, fun v hv => (hrV hv).2, hinj.mono fun v hv => (hrV hv).1⟩
  choose! r hr hrO hrinj using hloc
  by_cases hOe : O = ∅
  · have : s = ∅ := eq_empty_of_subset hsO hOe
    refine ⟨fun _ => ∅, fun _ => MeasurableSet.empty, fun _ _ _ => disjoint_bot_left, ?_,
      fun _ => injOn_empty _⟩
    simp [this]
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun u : O => ball (u : ℂ) (r u)) fun _ => isOpen_ball
  have hTne : T.Nonempty := by
    obtain ⟨u, hu⟩ := Set.nonempty_iff_ne_empty.2 hOe
    have : (u : ℂ) ∈ ⋃ v : O, ball (v : ℂ) (r v) :=
      mem_iUnion.2 ⟨⟨u, hu⟩, mem_ball_self (hr u hu)⟩
    rw [← hTU] at this
    obtain ⟨v, hv, -⟩ := mem_iUnion₂.1 this
    exact ⟨v, hv⟩
  obtain ⟨b, hb⟩ := hTc.exists_eq_range hTne
  set B : ℕ → Set ℂ := fun n => ball ((b n : O) : ℂ) (r (b n)) with hB
  have hcovO : O ⊆ ⋃ n, B n := by
    intro u hu
    have : u ∈ ⋃ v : O, ball (v : ℂ) (r v) := mem_iUnion.2 ⟨⟨u, hu⟩, mem_ball_self (hr u hu)⟩
    rw [← hTU, hb] at this
    obtain ⟨v, ⟨n, rfl⟩, hv⟩ := mem_iUnion₂.1 this
    exact mem_iUnion.2 ⟨n, hv⟩
  refine ⟨fun n => s ∩ disjointed B n, fun n =>
    hs.inter (MeasurableSet.disjointed (fun _ => measurableSet_ball) n), fun m n hmn =>
    Disjoint.mono inter_subset_right inter_subset_right (disjoint_disjointed B hmn), ?_,
    fun n => (hrinj _ (b n).2).mono (inter_subset_right.trans (disjointed_subset B n))⟩
  rw [← inter_iUnion, iUnion_disjointed]
  exact (inter_eq_left.2 (hsO.trans hcovO)).symm

/-- **Images of measurable sets under holomorphic maps with `G' ≠ 0` are measurable**
(Lusin–Souslin on the injective pieces). -/
theorem measurableSet_image_of_deriv_ne_zero {G : ℂ → ℂ} {O s : Set ℂ} (hO : IsOpen O)
    (hsO : s ⊆ O) (hs : MeasurableSet s)
    (hG : ∀ u ∈ O, DifferentiableAt ℂ G u ∧ deriv G u ≠ 0) : MeasurableSet (G '' s) := by
  obtain ⟨A, hAm, -, hAcov, hAinj⟩ := exists_injOn_pieces hO hsO hs hG
  rw [hAcov, image_iUnion]
  refine MeasurableSet.iUnion fun n => (hAm n).image_of_continuousOn_injOn ?_ (hAinj n)
  intro u hu
  have hus : u ∈ s := by rw [hAcov]; exact mem_iUnion.2 ⟨n, hu⟩
  exact (hG u (hsO hus)).1.continuousAt.continuousWithinAt

section Surface

open LiZhongQC
open scoped Manifold ContDiff

universe u

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y]

/-- Total flat area of an image, with equality when the natural-coordinate map is injective. -/
theorem flatArea_image_le_and_eq_of_injOn {q : Y → ℂ → ℂ} {x : ℕ → Y} {P : ℕ → Set Y}
    (hP : IsChartPartition Y x P) {G : ℂ → Y} {O s : Set ℂ} (hO : IsOpen O) (hsO : s ⊆ O)
    (hs : MeasurableSet s) (hG : ∀ u ∈ O, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G u)
    (hnat : ∀ u ∈ O, ∀ y : Y, G u ∈ (chartAt ℂ y).source →
      ‖q y (chartComp G y u)‖ * ‖deriv (chartComp G y) u‖ ^ 2 = 1) :
    let A := ∑' i, ∫⁻ z in chartAt ℂ (x i) '' (P i ∩ G '' s), ENNReal.ofReal ‖q (x i) z‖
    A ≤ volume s ∧ (InjOn G s → A = volume s) := by
  intro A
  classical
  obtain ⟨hPsm, hPd, hPc⟩ := hP
  have hGc : ContinuousOn G O := fun w hw => (hG w hw).continuousAt.continuousWithinAt
  set H : ℕ → ℂ → ℂ := fun i => chartComp G (x i) with hH
  set D : ℕ → Set ℂ := fun i => O ∩ G ⁻¹' (chartAt ℂ (x i)).source with hD
  set S : ℕ → Set ℂ := fun i => s ∩ G ⁻¹' P i with hS
  have hDo : ∀ i, IsOpen (D i) := fun i =>
    hGc.isOpen_inter_preimage hO (chartAt ℂ (x i)).open_source
  have hHd : ∀ i, ∀ w ∈ D i, DifferentiableAt ℂ (H i) w := fun i w hw => by
    have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (chartAt ℂ (x i) ∘ G) w :=
      (mdifferentiableAt_atlas (chart_mem_atlas ℂ (x i)) hw.2).comp w (hG w hw.1)
    exact mdifferentiableAt_iff_differentiableAt.1 h1
  have hHne : ∀ i, ∀ w ∈ D i, DifferentiableAt ℂ (H i) w ∧ deriv (H i) w ≠ 0 := fun i w hw => by
    refine ⟨hHd i w hw, fun h0 => ?_⟩
    have := hnat w hw.1 (x i) hw.2
    rw [show chartComp G (x i) = H i from rfl, h0, norm_zero] at this
    norm_num at this
  have hSeq : ∀ i, S i = s ∩ {w | w ∈ D i ∧ H i w ∈ chartAt ℂ (x i) '' P i} := fun i => by
    ext w
    constructor
    · rintro ⟨hw, hwP⟩
      exact ⟨hw, ⟨hsO hw, (hPsm i).1 hwP⟩, G w, hwP, rfl⟩
    · rintro ⟨hw, ⟨-, hws⟩, p, hp, hpw⟩
      refine ⟨hw, ?_⟩
      have : p = G w := (chartAt ℂ (x i)).injOn ((hPsm i).1 hp) hws hpw
      show G w ∈ P i
      rw [← this]; exact hp
  have hSm : ∀ i, MeasurableSet (S i) := fun i => by
    rw [hSeq i]
    exact hs.inter (s26v_a_measurableSet_inter_preimage (hDo i).measurableSet
      (fun w hw => (hHd i w hw).continuousAt.continuousWithinAt) (hPsm i).2)
  have hSD : ∀ i, S i ⊆ D i := fun i w hw => ⟨hsO hw.1, (hPsm i).1 hw.2⟩
  have himg : ∀ i, chartAt ℂ (x i) '' (P i ∩ G '' s) = H i '' S i := fun i => by
    ext z
    constructor
    · rintro ⟨_, ⟨hp, w, hw, rfl⟩, rfl⟩
      exact ⟨w, ⟨hw, hp⟩, rfl⟩
    · rintro ⟨w, ⟨hw, hwP⟩, rfl⟩
      exact ⟨G w, ⟨hwP, w, hw, rfl⟩, rfl⟩
  have hJac (i : ℕ) :
      (∫⁻ w in S i, ‖deriv (H i) w‖ₑ ^ 2 * ENNReal.ofReal ‖q (x i) (H i w)‖) = volume (S i) := by
    calc
      _ = ∫⁻ _ in S i, 1 := by
        refine setLIntegral_congr_fun (hSm i) fun w hw => ?_
        have h1 := hnat w (hSD i hw).1 (x i) (hSD i hw).2
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
          ← ENNReal.ofReal_mul (by positivity), mul_comm, ← ENNReal.ofReal_one]
        congr 1
      _ = _ := by rw [setLIntegral_const, one_mul]
  have hpiece (i : ℕ) :
      (∫⁻ z in chartAt ℂ (x i) '' (P i ∩ G '' s), ENNReal.ofReal ‖q (x i) z‖) ≤ volume (S i) := by
    rw [himg i, ← hJac i]
    exact lintegral_image_le_of_deriv_ne_zero (hDo i) (hSD i) (hSm i) (hHne i) _
  have hpiece_eq (hGi : InjOn G s) (i : ℕ) :
      (∫⁻ z in chartAt ℂ (x i) '' (P i ∩ G '' s), ENNReal.ofReal ‖q (x i) z‖) = volume (S i) := by
    have hHinj : InjOn (H i) (S i) := fun u hu v hv he =>
      hGi hu.1 hv.1 ((chartAt ℂ (x i)).injOn (hSD i hu).2 (hSD i hv).2 he)
    rw [himg i, lintegral_image_eq_of_holomorphic_injOn (hSm i) (fun w hw => hHd i w (hSD i hw)) hHinj,
      hJac i]
  have hSdisj : Pairwise fun i j => Disjoint (S i) (S j) := fun i j hij =>
    Set.disjoint_left.2 fun w hi hj => Set.disjoint_left.1 (hPd hij) hi.2 hj.2
  have hScov : s = ⋃ i, S i := by
    ext w
    constructor
    · intro hw
      have : G w ∈ ⋃ i, P i := by rw [hPc]; trivial
      obtain ⟨i, hi⟩ := mem_iUnion.1 this
      exact mem_iUnion.2 ⟨i, hw, hi⟩
    · intro hw
      obtain ⟨i, hi⟩ := mem_iUnion.1 hw
      exact hi.1
  have hsum : (∑' i, volume (S i)) = volume s := by
    rw [← measure_iUnion hSdisj hSm, ← hScov]
  exact ⟨(tsum_le_tsum hpiece).trans_eq hsum, fun hGi => (tsum_congr (hpiece_eq hGi)).trans hsum⟩

/-- **Swept flat area on a surface.** Let `G : ℂ → Y` be holomorphic on an open `O ⊇ s` and a
natural parameter of `q` there: `|q_y(φ_y(G u))| · |(φ_y ∘ G)'(u)|² = 1` in every chart. Then the
flat area of `G(s)`, computed on a chart partition, is at most `vol(s)`. For the vertical flow from a
horizontal interval `I` over times `|t| < T`, this is `area ≤ 2T|I|`. -/
theorem flatArea_image_le {q : Y → ℂ → ℂ} {x : ℕ → Y} {P : ℕ → Set Y}
    (hP : IsChartPartition Y x P) {G : ℂ → Y} {O s : Set ℂ} (hO : IsOpen O) (hsO : s ⊆ O)
    (hs : MeasurableSet s) (hG : ∀ u ∈ O, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G u)
    (hnat : ∀ u ∈ O, ∀ y : Y, G u ∈ (chartAt ℂ y).source →
      ‖q y (chartComp G y u)‖ * ‖deriv (chartComp G y) u‖ ^ 2 = 1) :
    ∑' i, ∫⁻ z in chartAt ℂ (x i) '' (P i ∩ G '' s), ENNReal.ofReal ‖q (x i) z‖ ≤ volume s :=
  (flatArea_image_le_and_eq_of_injOn hP hO hsO hs hG hnat).1

/-- The **flat density** `1_W · |q|^{1/2}` of a set `W`, in the preferred charts. -/
def flatDensity (q : Y → ℂ → ℂ) (W : Set Y) : Y → ℂ → ℝ≥0∞ := fun x =>
  {z | z ∈ (chartAt ℂ x).target ∧ (chartAt ℂ x).symm z ∈ W}.indicator
    fun z => ENNReal.ofReal (Real.sqrt ‖q x z‖)

omit [IsManifold 𝓘(ℂ) 1 Y] in
/-- A holomorphic quadratic differential has measurable chart coefficients. -/
theorem measurable_coeff_of_isHolQuadDiff {q : Y → ℂ → ℂ} (hq : IsHolQuadDiff q) (x : Y) :
    Measurable (q x) := by
  classical
  have hq' : IsDiffFamily 2 0 q ∧ ∀ x : Y, DifferentiableOn ℂ (q x) (chartAt ℂ x).target := hq
  have e : q x = (chartAt ℂ x).target.piecewise (q x) (fun _ => 0) := by
    funext z
    by_cases hz : z ∈ (chartAt ℂ x).target
    · rw [Set.piecewise_eq_of_mem _ _ _ hz]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hz, hq'.1.1 x z hz]
  rw [e]
  exact (hq'.2 x).continuousOn.measurable_piecewise continuousOn_const
    (chartAt ℂ x).open_target.measurableSet

omit [IsManifold 𝓘(ℂ) 1 Y] in
/-- **The flat density is a density family** when the chart traces of `W` are measurable. -/
theorem isDensityFamily_flatDensity {q : Y → ℂ → ℂ} (hq : IsHolQuadDiff q) {W : Set Y}
    (hW : ∀ x : Y, MeasurableSet {z | z ∈ (chartAt ℂ x).target ∧ (chartAt ℂ x).symm z ∈ W}) :
    IsDensityFamily (flatDensity q W) := by
  refine ⟨fun x => ?_, fun x y => Eventually.of_forall fun z hz hzy => ?_⟩
  · exact (ENNReal.measurable_ofReal.comp
      ((measurable_coeff_of_isHolQuadDiff hq x).norm.sqrt)).indicator (hW x)
  · set τ := chartTransition y x with hτ
    have hτz : τ z ∈ (chartAt ℂ y).target := (chartAt ℂ y).map_source hzy
    have hsymm : (chartAt ℂ y).symm (τ z) = (chartAt ℂ x).symm z := (chartAt ℂ y).left_inv hzy
    have hlaw := s26u_law hq x y hz hzy
    by_cases hzW : (chartAt ℂ x).symm z ∈ W
    · have h1 : z ∈ {z | z ∈ (chartAt ℂ x).target ∧ (chartAt ℂ x).symm z ∈ W} := ⟨hz, hzW⟩
      have h2 : τ z ∈ {z | z ∈ (chartAt ℂ y).target ∧ (chartAt ℂ y).symm z ∈ W} :=
        ⟨hτz, by rw [hsymm]; exact hzW⟩
      simp only [flatDensity, indicator_of_mem h1, indicator_of_mem h2]
      rw [hlaw, norm_mul, norm_pow, Real.sqrt_mul (norm_nonneg _), Real.sqrt_sq (norm_nonneg _),
        ENNReal.ofReal_mul (Real.sqrt_nonneg _), ofReal_norm]
    · have h1 : z ∉ {z | z ∈ (chartAt ℂ x).target ∧ (chartAt ℂ x).symm z ∈ W} :=
        fun h => hzW h.2
      have h2 : τ z ∉ {z | z ∈ (chartAt ℂ y).target ∧ (chartAt ℂ y).symm z ∈ W} :=
        fun h => hzW (by rw [← hsymm]; exact h.2)
      simp only [flatDensity, indicator_of_notMem h1, indicator_of_notMem h2, zero_mul]

variable [IsManifold 𝓘(ℂ) ω Y]

/-- **The swept density has area at most `vol(s)`.** For a natural-parameter `G` on an open
`O ⊇ s`, with `W = G(s)` having measurable chart traces, `∬ (1_W |q|^{1/2})² ≤ vol(s)`. -/
theorem densityArea_flatDensity_image_le {q : Y → ℂ → ℂ} (hq : IsHolQuadDiff q)
    {x : ℕ → Y} {P : ℕ → Set Y} (hP : IsChartPartition Y x P) {G : ℂ → Y} {O s : Set ℂ}
    (hO : IsOpen O) (hsO : s ⊆ O) (hs : MeasurableSet s)
    (hG : ∀ u ∈ O, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G u)
    (hnat : ∀ u ∈ O, ∀ y : Y, G u ∈ (chartAt ℂ y).source →
      ‖q y (chartComp G y u)‖ * ‖deriv (chartComp G y) u‖ ^ 2 = 1)
    (hW : ∀ y : Y, MeasurableSet {z | z ∈ (chartAt ℂ y).target ∧ (chartAt ℂ y).symm z ∈ G '' s}) :
    densityArea (flatDensity q (G '' s)) ≤ volume s := by
  rw [densityArea_eq_tsum (isDensityFamily_flatDensity hq hW) hP]
  refine le_trans (le_of_eq (tsum_congr fun i => ?_)) (flatArea_image_le hP hO hsO hs hG hnat)
  obtain ⟨hPsm, -, -⟩ := hP
  set M := {z | z ∈ (chartAt ℂ (x i)).target ∧ (chartAt ℂ (x i)).symm z ∈ G '' s} with hM
  have hsq : ∀ z, flatDensity q (G '' s) (x i) z ^ 2 =
      M.indicator (fun z => ENNReal.ofReal ‖q (x i) z‖) z := fun z => by
    by_cases hz : z ∈ M
    · simp only [flatDensity, ← hM, indicator_of_mem hz]
      rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (norm_nonneg _)]
    · simp only [flatDensity, ← hM, indicator_of_notMem hz]
      norm_num
  simp_rw [hsq]
  rw [setLIntegral_indicator (hW (x i))]
  have hset : chartAt ℂ (x i) '' P i ∩ M = chartAt ℂ (x i) '' (P i ∩ G '' s) := by
    ext z
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, -, hpW⟩
      rw [(chartAt ℂ (x i)).left_inv ((hPsm i).1 hp)] at hpW
      exact ⟨p, ⟨hp, hpW⟩, rfl⟩
    · rintro ⟨p, ⟨hp, hpW⟩, rfl⟩
      refine ⟨⟨p, hp, rfl⟩, (chartAt ℂ (x i)).map_source ((hPsm i).1 hp), ?_⟩
      rw [(chartAt ℂ (x i)).left_inv ((hPsm i).1 hp)]
      exact hpW
  rw [inter_comm, hset]


/-- The square of the flat density gives the norm of the differential on each chart piece. -/
theorem densityArea_flatDensity_eq_partition {q : Y → ℂ → ℂ} {W : Set Y}
    {x : ℕ → Y} {P : ℕ → Set Y} (hP : IsChartPartition Y x P)
    (hW : ∀ y : Y, MeasurableSet {z | z ∈ (chartAt ℂ y).target ∧ (chartAt ℂ y).symm z ∈ W})
    (hρ : IsDensityFamily (flatDensity q W)) :
    densityArea (flatDensity q W) =
      ∑' i, ∫⁻ z in chartAt ℂ (x i) '' (P i ∩ W), ENNReal.ofReal ‖q (x i) z‖ := by
  rw [densityArea_eq_tsum hρ hP]
  refine tsum_congr fun i => ?_
  obtain ⟨hPsm, -, -⟩ := hP
  set M := {z | z ∈ (chartAt ℂ (x i)).target ∧ (chartAt ℂ (x i)).symm z ∈ W} with hM
  have hsq : ∀ z, flatDensity q (W) (x i) z ^ 2 =
      M.indicator (fun z => ENNReal.ofReal ‖q (x i) z‖) z := fun z => by
    by_cases hz : z ∈ M
    · simp only [flatDensity, ← hM, indicator_of_mem hz]
      rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (norm_nonneg _)]
    · simp only [flatDensity, ← hM, indicator_of_notMem hz]
      norm_num
  simp_rw [hsq]
  rw [setLIntegral_indicator (hW (x i))]
  have hset : chartAt ℂ (x i) '' P i ∩ M = chartAt ℂ (x i) '' (P i ∩ W) := by
    ext z
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, -, hpW⟩
      rw [(chartAt ℂ (x i)).left_inv ((hPsm i).1 hp)] at hpW
      exact ⟨p, ⟨hp, hpW⟩, rfl⟩
    · rintro ⟨p, ⟨hp, hpW⟩, rfl⟩
      refine ⟨⟨p, hp, rfl⟩, (chartAt ℂ (x i)).map_source ((hPsm i).1 hp), ?_⟩
      rw [(chartAt ℂ (x i)).left_inv ((hPsm i).1 hp)]
      exact hpW
  rw [inter_comm, hset]

/-- **Swept area for any flat density family** (e.g. the lifted differential, ANSWER Q0007): as
`densityArea_flatDensity_image_le`, with the density-family property assumed instead of `hq`. -/
theorem densityArea_flatDensity_image_le_of_family {q : Y → ℂ → ℂ}
    {x : ℕ → Y} {P : ℕ → Set Y} (hP : IsChartPartition Y x P) {G : ℂ → Y} {O s : Set ℂ}
    (hO : IsOpen O) (hsO : s ⊆ O) (hs : MeasurableSet s)
    (hG : ∀ u ∈ O, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G u)
    (hnat : ∀ u ∈ O, ∀ y : Y, G u ∈ (chartAt ℂ y).source →
      ‖q y (chartComp G y u)‖ * ‖deriv (chartComp G y) u‖ ^ 2 = 1)
    (hW : ∀ y : Y, MeasurableSet {z | z ∈ (chartAt ℂ y).target ∧ (chartAt ℂ y).symm z ∈ G '' s})
    (hρ : IsDensityFamily (flatDensity q (G '' s))) :
    densityArea (flatDensity q (G '' s)) ≤ volume s := by
  rw [densityArea_flatDensity_eq_partition hP hW hρ]
  exact flatArea_image_le hP hO hsO hs hG hnat

omit [IsManifold 𝓘(ℂ) ω Y] in
/-- **Measurable chart traces of an image.** If `G` is holomorphic on an open `O ⊇ s` with
nonvanishing chart derivatives, the chart traces of `G(s)` are measurable. -/
theorem measurableSet_chartTrace_image {G : ℂ → Y} {O s : Set ℂ} (hO : IsOpen O)
    (hsO : s ⊆ O) (hs : MeasurableSet s) (hG : ∀ u ∈ O, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G u)
    (hne : ∀ u ∈ O, ∀ y : Y, G u ∈ (chartAt ℂ y).source → deriv (chartComp G y) u ≠ 0)
    (y : Y) :
    MeasurableSet {z | z ∈ (chartAt ℂ y).target ∧ (chartAt ℂ y).symm z ∈ G '' s} := by
  have hGc : ContinuousOn G O := fun w hw => (hG w hw).continuousAt.continuousWithinAt
  set D := O ∩ G ⁻¹' (chartAt ℂ y).source with hD
  have hDo : IsOpen D := hGc.isOpen_inter_preimage hO (chartAt ℂ y).open_source
  have hH : ∀ u ∈ D, DifferentiableAt ℂ (chartComp G y) u ∧ deriv (chartComp G y) u ≠ 0 :=
    fun u hu => by
      have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (chartAt ℂ y ∘ G) u :=
        (mdifferentiableAt_atlas (chart_mem_atlas ℂ y) hu.2).comp u (hG u hu.1)
      exact ⟨mdifferentiableAt_iff_differentiableAt.1 h1, hne u hu.1 y hu.2⟩
  have heq : {z | z ∈ (chartAt ℂ y).target ∧ (chartAt ℂ y).symm z ∈ G '' s} =
      chartComp G y '' (s ∩ D) := by
    ext z
    constructor
    · rintro ⟨hz, u, hu, hGu⟩
      have hsrc : G u ∈ (chartAt ℂ y).source := by rw [hGu]; exact (chartAt ℂ y).map_target hz
      refine ⟨u, ⟨hu, hsO hu, hsrc⟩, ?_⟩
      show chartAt ℂ y (G u) = z
      rw [hGu]; exact (chartAt ℂ y).right_inv hz
    · rintro ⟨u, ⟨hu, -, hsrc⟩, rfl⟩
      refine ⟨(chartAt ℂ y).map_source hsrc, u, hu, ?_⟩
      exact ((chartAt ℂ y).left_inv hsrc).symm
  rw [heq]
  exact measurableSet_image_of_deriv_ne_zero hDo inter_subset_right
    (hs.inter hDo.measurableSet) hH

/-- **The swept density has area at most `vol(s)`**, with the chart traces now automatic. -/
theorem densityArea_flatDensity_image_le' {q : Y → ℂ → ℂ} (hq : IsHolQuadDiff q)
    {x : ℕ → Y} {P : ℕ → Set Y} (hP : IsChartPartition Y x P) {G : ℂ → Y} {O s : Set ℂ}
    (hO : IsOpen O) (hsO : s ⊆ O) (hs : MeasurableSet s)
    (hG : ∀ u ∈ O, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G u)
    (hnat : ∀ u ∈ O, ∀ y : Y, G u ∈ (chartAt ℂ y).source →
      ‖q y (chartComp G y u)‖ * ‖deriv (chartComp G y) u‖ ^ 2 = 1) :
    densityArea (flatDensity q (G '' s)) ≤ volume s := by
  refine densityArea_flatDensity_image_le hq hP hO hsO hs hG hnat
    (measurableSet_chartTrace_image hO hsO hs hG (fun u hu y hy h0 => ?_))
  have := hnat u hu y hy
  rw [h0, norm_zero] at this
  norm_num at this

/-- **Swept density of a Li–Zhong natural map.** If `G` is natural (`s26v_a_IsNatAt`, a local
inverse of a natural parameter) at every point of an open `O ⊇ s`, the density `1_{G(s)}|q|^{1/2}`
has area at most `vol(s)`. -/
theorem densityArea_flatDensity_natAt_le {q : Y → ℂ → ℂ} (hq : IsHolQuadDiff q)
    {x : ℕ → Y} {P : ℕ → Set Y} (hP : IsChartPartition Y x P) {G : ℂ → Y} {O s : Set ℂ}
    (hO : IsOpen O) (hsO : s ⊆ O) (hs : MeasurableSet s)
    (hnat : ∀ u ∈ O, s26v_a_IsNatAt q G u) :
    densityArea (flatDensity q (G '' s)) ≤ volume s := by
  refine densityArea_flatDensity_image_le' hq hP hO hsO hs (fun u hu => ?_) fun u hu y hy => ?_
  · have hd := s26v_a_natAt_differentiableAt hq (hnat u hu) (G u) (mem_chart_source ℂ (G u))
    refine mdifferentiableAt_of_differentiableAt_localExpr (hnat u hu).1 ?_
    simpa [localExpr, Function.comp_def] using hd
  · obtain ⟨v, hv, hqv⟩ := s26v_a_natAt_chart hq (hnat u hu) y hy
    have hdv : deriv (chartComp G y) u = v := hv.deriv
    rw [hdv]
    have h := congrArg norm hqv
    rw [norm_mul, norm_pow, norm_one] at h
    exact h

end Surface

end Thurston
