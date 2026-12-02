module

public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Thurston.Levy.CapCrossingLength
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Thurston.Levy.CapLoopLength
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Thurston.Levy.ChartFlatLength
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Thurston.Levy.CapBandChart

@[expose] public section

/-! # Intrinsic flat length of piecewise smooth paths -/

open Set Function Filter Metric Topology MeasureTheory LiZhongQC
open scoped BigOperators Manifold ContDiff ENNReal NNReal Interval

noncomputable section
namespace Thurston

section

/-- A finite interval subdivision with Lipschitz pieces gives one
Lipschitz bound on any clipped subinterval. -/
theorem lipschitzOnWith_Icc_of_subdivision {Y : Type*} [PseudoMetricSpace Y]
    {n : ℕ} (τ : Fin (n + 1) → ℝ) (hτ : Monotone τ) {f : ℝ → Y}
    {u v : ℝ} (hu : τ 0 ≤ u) (hv : v ≤ τ (Fin.last n))
    (K : ℝ≥0) (h : ∀ i : Fin n,
      LipschitzOnWith K f (Icc (τ i.castSucc) (τ i.succ) ∩ Icc u v)) :
    LipschitzOnWith K f (Icc u v) := by
  classical
  apply LipschitzOnWith.of_dist_le_mul
  have hLe (a b : ℝ) (ha : a ∈ Icc u v) (hb : b ∈ Icc u v) (hab : a ≤ b) :
      dist (f a) (f b) ≤ (K : ℝ) * dist a b := by
    let clip (x : ℝ) := max a (min b x)
    have hClip : Monotone clip := fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)
    have ht₀ : clip (τ 0) = a := by
      apply max_eq_left
      exact (min_le_right _ _).trans (hu.trans ha.1)
    have ht₁ : clip (τ (Fin.last n)) = b := by
      unfold clip
      rw [min_eq_left (hb.2.trans hv), max_eq_right hab]
    let s (i : ℕ) := if hi : i ≤ n then clip (τ ⟨i, Nat.lt_succ_of_le hi⟩) else b
    have hs₀ : s 0 = a := by
      unfold s
      rw [dite_eq_left (Nat.zero_le n)]
      exact ht₀
    have hs₁ : s n = b := by
      unfold s
      rw [dite_eq_left (le_refl n)]
      exact ht₁
    have hStep (j : ℕ) (hj : j < n) :
        dist (f (s j)) (f (s (j + 1))) ≤ (K : ℝ) * (s (j + 1) - s j) := by
      let i : Fin n := ⟨j, hj⟩
      let x := τ i.castSucc
      let y := τ i.succ
      have hxy : x ≤ y := hτ (Fin.castSucc_le_succ i)
      have hx : s j = clip x := by simp only [s, hj.le, dite_true, x]; rfl
      have hy : s (j + 1) = clip y := by simp only [s, Nat.succ_le_of_lt hj, dite_true, y]; rfl
      rw [hx, hy]
      by_cases he : clip x = clip y
      · rw [he, dist_self, sub_self, mul_zero]
      have hxb : x ≤ b := by
        by_contra! hxb
        apply he
        change max a (min b x) = max a (min b y)
        rw [min_eq_left hxb.le, min_eq_left (hxb.le.trans hxy)]
      have hay : a ≤ y := by
        by_contra! hay
        apply he
        change max a (min b x) = max a (min b y)
        rw [max_eq_left ((min_le_right _ _).trans (hxy.trans hay.le)),
          max_eq_left ((min_le_right _ _).trans hay.le)]
      have haClip (t : ℝ) : a ≤ clip t := le_max_left _ _
      have hClipb (t : ℝ) : clip t ≤ b := max_le hab (min_le_left _ _)
      have hxLow : x ≤ clip x := le_max_of_le_right (le_min hxb le_rfl)
      have hyHi : clip y ≤ y := max_le hay (min_le_right _ _)
      have hm₁ : clip x ∈ Icc x y ∩ Icc u v :=
        ⟨⟨hxLow, (hClip hxy).trans hyHi⟩, ha.1.trans (haClip x) , (hClipb x).trans hb.2⟩
      have hm₂ : clip y ∈ Icc x y ∩ Icc u v :=
        ⟨⟨hxLow.trans (hClip hxy), hyHi⟩, ha.1.trans (haClip y), (hClipb y).trans hb.2⟩
      have hd := (h i).dist_le_mul _ hm₁ _ hm₂
      rwa [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 (hClip hxy)), neg_sub] at hd
    calc
      dist (f a) (f b) ≤ ∑ j ∈ Finset.range n, dist (f (s j)) (f (s (j + 1))) := by
        simpa only [Function.comp_apply, hs₀, hs₁, Nat.succ_eq_add_one] using
          (dist_le_range_sum_dist (f ∘ s) n)
      _ ≤ ∑ j ∈ Finset.range n, (K : ℝ) * (s (j + 1) - s j) :=
        Finset.sum_le_sum fun j hj => hStep j (Finset.mem_range.1 hj)
      _ = (K : ℝ) * dist a b := by
        rw [← Finset.mul_sum, Finset.sum_range_sub, hs₀, hs₁,
          Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hab), neg_sub]
  intro a ha b hb
  rcases le_total a b with hab | hba
  · exact hLe a b ha hb hab
  · simpa only [dist_comm] using hLe b a hb ha hba

end

section

/-- A path lying locally in charts with Lipschitz expressions along
the parameter interval has a finite chart subdivision for its flat
length. -/
theorem exists_chart_subdivision_on_interval
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {a b : X} (γ : Path a b) {s t : ℝ} (hst : s ≤ t)
    (hloc : ∀ x ∈ Icc s t, ∃ (y : X) (U : Set ℝ), U ∈ 𝓝 x ∧
      γ.extend '' U ⊆ (chartAt ℂ y).source ∧
      ∃ K : ℝ≥0, LipschitzOnWith K (fun v : ℝ => chartAt ℂ y (γ.extend v)) (U ∩ Icc s t)) :
    ∃ (n : ℕ) (τ : Fin (n + 1) → ℝ) (y : Fin n → X),
      τ 0 = s ∧ τ (Fin.last n) = t ∧ Monotone τ ∧
      ∀ i : Fin n, γ.extend '' Icc (τ i.castSucc) (τ i.succ) ⊆ (chartAt ℂ (y i)).source ∧
        ∃ K : ℝ≥0, LipschitzOnWith K (fun v : ℝ => chartAt ℂ (y i) (γ.extend v))
          (Icc (τ i.castSucc) (τ i.succ)) := by
  let I := Icc s t
  choose y U hU hsrc hLip using fun x : I => hloc x x.2
  let V (t : I) := interior (U t)
  have hCover : I ⊆ ⋃ t : I, V t := fun t ht =>
    mem_iUnion.2 ⟨⟨t, ht⟩, mem_interior_iff_mem_nhds.2 (hU ⟨t, ht⟩)⟩
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric (c := V) isCompact_Icc
    (fun _ => isOpen_interior) hCover
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 ((t - s) / δ))
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans ((le_max_left _ _).trans_lt hn)
  have hstep : (t - s) / (n : ℝ) < δ := by
    apply (div_lt_iff₀ hn₀).2
    have h := (div_lt_iff₀ hδ).1 ((le_max_right _ _).trans_lt hn)
    linarith [mul_comm (n : ℝ) δ]
  let τ (i : Fin (n + 1)) : ℝ := s + (t - s) * ((i.val : ℝ) / n)
  have hs : τ 0 = s := by simp [τ]
  have ht : τ (Fin.last n) = t := by simp [τ, hn₀.ne']
  have hm : Monotone τ := fun _ _ hij => add_le_add_right
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Nat.cast_le.2 hij) hn₀.le)
      (sub_nonneg.2 hst)) _
  have hτ (i : Fin (n + 1)) : τ i ∈ I :=
    ⟨hs ▸ hm (Fin.zero_le i), ht ▸ hm (Fin.le_last i)⟩
  have hpiece (i : Fin n) : ∃ t : I, Icc (τ i.castSucc) (τ i.succ) ⊆ U t := by
    obtain ⟨x, hB⟩ := hball (τ i.castSucc) (hτ _)
    refine ⟨x, fun u hu => interior_subset (hB ?_)⟩
    rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hu.1)]
    have hdiff : τ i.succ - τ i.castSucc = (t - s) / (n : ℝ) := by
      simp only [τ, Fin.val_succ, Fin.val_castSucc, Nat.cast_succ]
      ring
    exact (sub_le_sub_right hu.2 _).trans_lt (hdiff ▸ hstep)
  choose t ht' using hpiece
  refine ⟨n, τ, fun i => y (t i), hs, ht, hm, fun i => ?_⟩
  obtain ⟨K, hK⟩ := hLip (t i)
  exact ⟨(image_mono (ht' i)).trans (hsrc (t i)), ⟨K, hK.mono
    (fun u hu => ⟨ht' i hu, (hτ i.castSucc).1.trans hu.1, hu.2.trans (hτ i.succ).2⟩)⟩⟩

end

section

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

/-- Finite piecewise smooth expressions in conformal charts give
Lipschitz coordinates on every interval lying in another chart. -/
theorem exists_lipschitzOnWith_of_piecewise_smooth_charts
    (γ : ℝ → X) {n : ℕ} (τ : Fin (n + 1) → ℝ) (hτ : Monotone τ)
    (e : Fin n → OpenPartialHomeomorph X ℂ)
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X)
    (p : Fin n → ℝ → ℂ)
    (h : ∀ i, let J := Icc (τ i.castSucc) (τ i.succ)
      ContDiffOn ℝ 1 (p i) J ∧ MapsTo (p i) J (e i).target ∧
        EqOn γ ((e i).symm ∘ p i) J)
    (d : OpenPartialHomeomorph X ℂ) (hd : d ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X)
    {u v : ℝ} (hu : τ 0 ≤ u) (hv : v ≤ τ (Fin.last n))
    (hSource : MapsTo γ (Icc u v) d.source) :
    ∃ K : ℝ≥0, LipschitzOnWith K (d ∘ γ) (Icc u v) := by
  classical
  have hPiece (i : Fin n) :
      ∃ K : ℝ≥0, LipschitzOnWith K (d ∘ γ)
        (Icc (τ i.castSucc) (τ i.succ) ∩ Icc u v) := by
    let J := Icc (τ i.castSucc) (τ i.succ)
    let W := (e i).target ∩ (e i).symm ⁻¹' d.source
    have hW : IsOpen W :=
      (e i).continuousOn_symm.isOpen_inter_preimage (e i).open_target d.open_source
    have hT : DifferentiableOn ℂ (d ∘ (e i).symm) W := fun w hw =>
      (mdifferentiableAt_iff_differentiableAt.1
        (((contMDiffAt_of_mem_maximalAtlas hd hw.2).mdifferentiableAt one_ne_zero).comp _
          ((contMDiffAt_symm_of_mem_maximalAtlas (he i) hw.1).mdifferentiableAt one_ne_zero))).differentiableWithinAt
    have hT' : ContDiffOn ℝ 1 (d ∘ (e i).symm) W := by
      intro z hz
      exact ((hT.analyticAt (hW.mem_nhds hz)).restrictScalars.contDiffAt).contDiffWithinAt
    have hMaps : MapsTo (p i) (J ∩ Icc u v) W := by
      intro x hx
      refine ⟨(h i).2.1 hx.1, ?_⟩
      change ((e i).symm ∘ p i) x ∈ d.source
      rw [← (h i).2.2 hx.1]
      exact hSource hx.2
    have hDiff : ContDiffOn ℝ 1 ((d ∘ (e i).symm) ∘ p i) (J ∩ Icc u v) :=
      hT'.comp ((h i).1.mono inter_subset_left) hMaps
    obtain ⟨K, hK⟩ := hDiff.exists_lipschitzOnWith (by norm_num)
      ((convex_Icc _ _).inter (convex_Icc _ _)) (isCompact_Icc.inter isCompact_Icc)
    refine ⟨K, fun x hx y hy => ?_⟩
    change edist (d (γ x)) (d (γ y)) ≤ (K : ℝ≥0∞) * edist x y
    rw [(h i).2.2 hx.1, (h i).2.2 hy.1]
    exact hK hx hy
  choose K hK using hPiece
  let B : ℝ≥0 := Finset.univ.sup K
  exact ⟨B, lipschitzOnWith_Icc_of_subdivision τ hτ hu hv B
    (fun i => (hK i).weaken (Finset.le_sup (Finset.mem_univ i)))⟩

end

section

/-- On one chart interval, flat length is bounded by the sum of the
horizontal and vertical variations of a continuous square root. -/
theorem chart_lintegral_le_flat_variations
    (q : ℂ → ℂ) (p b : ℝ → ℂ) {s t : ℝ} (hst : s ≤ t)
    (hRoot : ∀ u ∈ Ioo s t, b u ^ 2 = q (p u))
    (hRe : IntervalIntegrable (fun u => |(b u * deriv p u).re|) volume s t)
    (hIm : IntervalIntegrable (fun u => |(b u * deriv p u).im|) volume s t) :
    (∫⁻ u in Ioo s t, phiDensity q (p u) * ‖deriv p u‖ₑ) ≤
      ENNReal.ofReal ((∫ u in s..t, |(b u * deriv p u).re|) +
        (∫ u in s..t, |(b u * deriv p u).im|)) := by
  let x (u : ℝ) := |(b u * deriv p u).re|
  let y (u : ℝ) := |(b u * deriv p u).im|
  have hInt : Integrable (fun u => x u + y u) (volume.restrict (Ioo s t)) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hst).1 (hRe.add hIm))
  have hNonneg : ∀ᵐ u ∂(volume.restrict (Ioo s t)), 0 ≤ x u + y u :=
    Filter.Eventually.of_forall fun _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
  rw [← intervalIntegral.integral_add hRe hIm, intervalIntegral.integral_of_le hst,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc, ofReal_integral_eq_lintegral_ofReal hInt hNonneg]
  apply setLIntegral_mono' measurableSet_Ioo
  intro u hu
  have hDensity : phiDensity q (p u) = ENNReal.ofReal ‖b u‖ := by
    rw [phiDensity, ← hRoot u hu, norm_pow, Real.sqrt_sq (norm_nonneg _)]
  rw [hDensity, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _), ← norm_mul]
  exact ENNReal.ofReal_le_ofReal (Complex.norm_le_abs_re_add_abs_im _)

end

section

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

/-- The intrinsic length of a path in a chart is bounded by the two
variations measured in that chart on the same interval. -/
theorem phiLengthOn_le_flat_variations
    {q : X → ℂ → ℂ} {a b : X} (γ : Path a b) {s t : ℝ} (hst : s ≤ t)
    (d : OpenPartialHomeomorph X ℂ) (hd : d ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X)
    (qD : ℂ → ℂ)
    (hcov : ∀ y z, z ∈ d.target → d.symm z ∈ (chartAt ℂ y).source →
      qD z = q y (chartAt ℂ y (d.symm z)) * deriv (chartAt ℂ y ∘ d.symm) z ^ 2)
    (p root : ℝ → ℂ) (hSrc : MapsTo γ.extend (Icc s t) d.source)
    (hExpr : EqOn p (d ∘ γ.extend) (Icc s t))
    (hRoot : ∀ u ∈ Ioo s t, root u ^ 2 = qD (p u))
    (hRe : IntervalIntegrable (fun u => |(root u * deriv p u).re|) volume s t)
    (hIm : IntervalIntegrable (fun u => |(root u * deriv p u).im|) volume s t)
    (hLoc : ∀ x ∈ Icc s t, ∃ (y : X) (U : Set ℝ), U ∈ 𝓝 x ∧
      γ.extend '' U ⊆ (chartAt ℂ y).source ∧
      ∃ K : ℝ≥0, LipschitzOnWith K (fun v : ℝ => chartAt ℂ y (γ.extend v)) (U ∩ Icc s t)) :
    phiLengthOn q γ s t ≤
      ENNReal.ofReal ((∫ u in s..t, |(root u * deriv p u).re|) +
        (∫ u in s..t, |(root u * deriv p u).im|)) := by
  obtain ⟨n, τ, y, hs, ht, hτ, hpart⟩ := exists_chart_subdivision_on_interval γ hst hLoc
  have hD : d ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X :=
    IsManifold.maximalAtlas_subset_of_le (by simp) hd
  rw [phiLengthOn_eq_chart_lintegral_of_partition γ d hD qD hcov hSrc n τ y hs ht hτ hpart]
  refine (le_of_eq ?_).trans (chart_lintegral_le_flat_variations qD p root hst hRoot hRe hIm)
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro u hu
  have hEq : p =ᶠ[𝓝 u] fun v => d (γ.extend v) := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
    exact hExpr ⟨hv.1.le, hv.2.le⟩
  change phiDensity qD (d (γ.extend u)) * ‖deriv (fun v => d (γ.extend v)) u‖ₑ =
    phiDensity qD (p u) * ‖deriv p u‖ₑ
  rw [← hEq.eq_of_nhds, ← hEq.deriv_eq]

end

section

/-- The horizontal and vertical speeds of a smooth chart piece are
integrable up to its endpoints. -/
theorem intervalIntegrable_flat_variation
    (p root : ℝ → ℂ) {s t : ℝ} (hst : s < t)
    (hp : ContDiffOn ℝ 1 p (Icc s t)) (hr : ContinuousOn root (Icc s t))
    (L : ℂ → ℝ) (hL : Continuous L) :
    IntervalIntegrable (fun u => |L (root u * deriv p u)|) volume s t := by
  have hD := hp.continuousOn_derivWithin (uniqueDiffOn_Icc hst) le_rfl
  have hC : ContinuousOn (fun u => |L (root u * derivWithin p (Icc s t) u)|) (Icc s t) :=
    (hL.continuousOn.comp (hr.mul hD) (mapsTo_univ _ _)).abs
  have hInt : IntervalIntegrable (fun u => |L (root u * derivWithin p (Icc s t) u)|) volume s t :=
    hC.intervalIntegrable_of_Icc hst.le
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hst.le] at hInt ⊢
  refine hInt.congr_fun ?_ measurableSet_Ioo
  intro u hu
  change |L (root u * derivWithin p (Icc s t) u)| = |L (root u * deriv p u)|
  rw [derivWithin_of_mem_nhds (mem_of_superset (isOpen_Ioo.mem_nhds hu) Ioo_subset_Icc_self)]

/-- Intrinsic lengths are subadditive along a finite subdivision. -/
theorem phiLengthOn_le_sum_subdivision
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {a b : X} (q : X → ℂ → ℂ) (γ : Path a b)
    {n : ℕ} (τ : Fin (n + 1) → ℝ) (hτ : Monotone τ) :
    phiLengthOn q γ (τ 0) (τ (Fin.last n)) ≤
      ∑ i : Fin n, phiLengthOn q γ (τ i.castSucc) (τ i.succ) := by
  induction n with
  | zero =>
    refine le_of_eq ?_
    simp only [Fin.last_zero, Fin.sum_univ_zero]
    refine le_antisymm ?_ bot_le
    unfold phiLengthOn
    refine iInf_le_of_le 0 (iInf_le_of_le (fun _ => τ 0)
      (iInf_le_of_le Fin.elim0 (iInf_le_of_le
        ⟨rfl, rfl, monotone_const, fun i => Fin.elim0 i⟩ ?_)))
    simp
  | succ n ih =>
    let ρ (i : Fin (n + 1)) := τ i.castSucc
    have hρ : Monotone ρ := fun i j hij => hτ hij
    have hSplit := LiZhongQC.s25i_split_le (q := q) γ
      (hτ (Fin.zero_le (Fin.last n).castSucc)) (hτ (Fin.le_last (Fin.last n).castSucc))
    refine hSplit.trans ?_
    rw [Fin.sum_univ_castSucc]
    exact add_le_add_left (ih ρ hρ) _

end

section

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

/-- A finite piecewise smooth chart decomposition has local Lipschitz
coordinates suitable for intrinsic flat length. -/
theorem exists_local_lipschitz_chart_of_piecewise_smooth
    {a b : X} (γ : Path a b) {n : ℕ} (τ : Fin (n + 1) → ℝ) (hτ : Monotone τ)
    (e : Fin n → OpenPartialHomeomorph X ℂ)
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X)
    (p : Fin n → ℝ → ℂ)
    (h : ∀ i, let J := Icc (τ i.castSucc) (τ i.succ)
      ContDiffOn ℝ 1 (p i) J ∧ MapsTo (p i) J (e i).target ∧
        EqOn γ.extend ((e i).symm ∘ p i) J)
    {s t : ℝ} (hs : τ 0 ≤ s) (ht : t ≤ τ (Fin.last n)) (u : ℝ) :
    ∃ (y : X) (U : Set ℝ), U ∈ 𝓝 u ∧
      γ.extend '' U ⊆ (chartAt ℂ y).source ∧
      ∃ K : ℝ≥0, LipschitzOnWith K (fun v : ℝ => chartAt ℂ y (γ.extend v)) (U ∩ Icc s t) := by
  let y := γ.extend u
  let d := chartAt ℂ y
  have hU : γ.extend ⁻¹' d.source ∈ 𝓝 u :=
    γ.continuous_extend.continuousAt.preimage_mem_nhds
      (d.open_source.mem_nhds (mem_chart_source ℂ y))
  obtain ⟨δ, hδ, hB⟩ := Metric.mem_nhds_iff.1 hU
  let l := max s (u - δ / 2)
  let r := min t (u + δ / 2)
  have hMap : MapsTo γ.extend (Icc l r) d.source := by
    intro w hw
    apply hB
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have h₁ := (le_max_right s (u - δ / 2)).trans hw.1
    have h₂ := hw.2.trans (min_le_right t (u + δ / 2))
    constructor <;> linarith
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_of_piecewise_smooth_charts γ.extend τ hτ e he p h
    d (IsManifold.chart_mem_maximalAtlas y) (hs.trans (le_max_left _ _))
    ((min_le_left _ _).trans ht) hMap
  have hB' : Metric.ball u (δ / 2) ⊆ Metric.ball u δ :=
    Metric.ball_subset_ball (by linarith)
  refine ⟨y, Metric.ball u (δ / 2), Metric.ball_mem_nhds _ (by positivity),
    image_subset_iff.2 (hB'.trans hB), K, hK.mono ?_⟩
  intro w hw
  have hI := hw.1
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hI
  exact ⟨max_le hw.2.1 (by linarith [hI.1]), le_min hw.2.2 (by linarith [hI.2])⟩

end

end Thurston
