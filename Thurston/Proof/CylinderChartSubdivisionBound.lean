module

public import Thurston.Proof.CylinderHeightBandIntersection
public import Thurston.Topology.IntervalOpenCover
public import Thurston.Levy.PiecewiseFlatLength

@[expose] public section

open Set Function Filter Topology MeasureTheory LiZhongQC TauCeti
open scoped ENNReal Manifold ContDiff Interval unitInterval

noncomputable section
namespace Thurston.FlatCylChart

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  {q : X → ℂ → ℂ} (D : FlatCylChart q)

/-- The crossing bound for a compact height band applies to every
finite smooth chart decomposition of a loop. -/
theorem height_band_mul_loopInt_le_of_chart_subdivision (hq : IsHolQuadDiff q)
    (β : C(Circle, X)) {c : ℝ} (hc : c ∈ Ioo 0 D.w)
    {u v : ℝ} (hu : 0 < u) (hv : v < D.w)
    {n : ℕ} (τ : Fin (n + 1) → ℝ) (hτ : StrictMono τ) (h₀ : τ 0 = 0)
    (h₁ : τ (Fin.last n) = 1)
    (e : Fin n → OpenPartialHomeomorph X ℂ)
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X)
    (qE : Fin n → ℂ → ℂ)
    (hCov : ∀ i a w, w ∈ (e i).target → (e i).symm w ∈ (chartAt ℂ a).source →
      qE i w = q a (chartAt ℂ a ((e i).symm w)) * deriv (chartAt ℂ a ∘ (e i).symm) w ^ 2)
    (p b : Fin n → ℝ → ℂ)
    (hPiece : ∀ i, let J := Icc (τ i.castSucc) (τ i.succ)
      ContDiffOn ℝ 1 (p i) J ∧ ContinuousOn (b i) J ∧
      MapsTo (p i) J (e i).target ∧ EqOn β.toBasedLoop.extend ((e i).symm ∘ p i) J ∧
      ∀ t ∈ J, b i t ^ 2 = qE i (p i t)) :
    ENNReal.ofReal (v - u) * (loopInt (D.levelCore c hc) β : ℝ≥0∞) ≤
      ENNReal.ofReal (∑ i : Fin n, ∫ t in (τ i.castSucc)..(τ i.succ), |(b i t * deriv (p i) t).re|) := by
  classical
  let ζ := β.toBasedLoop.extend
  let K := {x ∈ D.annulus.image | D.height x ∈ Icc u v}
  have hK : IsClosed K := (D.isCompact_height_band hu hv).isClosed
  let U (j : Bool) : Set ℝ := ζ ⁻¹' (if j then D.annulus.image else Kᶜ)
  have hOpen (j : Bool) : IsOpen (U j) := by
    apply β.toBasedLoop.continuous_extend.isOpen_preimage
    cases j
    · exact hK.isOpen_compl
    · exact D.annulus.isOpen_image_dom
  have hCover (t : ℝ) : t ∈ ⋃ j, U j := by
    by_cases ht : ζ t ∈ K
    · exact mem_iUnion.2 ⟨true, ht.1⟩
    · exact mem_iUnion.2 ⟨false, ht⟩
  have hLt (i : Fin n) : τ i.castSucc < τ i.succ := hτ Fin.castSucc_lt_succ
  have hRefine (i : Fin n) := exists_interval_subdivision_subordinate U hOpen (hLt i)
    (fun x _ => hCover x)
  choose m θ side ha hb hmono hSub using hRefine
  let Pieces := Σ i : Fin n, Fin (m i)
  letI : Fintype Pieces := inferInstanceAs (Fintype (Σ i : Fin n, Fin (m i)))
  let left (i : Pieces) := θ i.1 i.2.castSucc
  let right (i : Pieces) := θ i.1 i.2.succ
  let φ (i : Pieces) (t : ℝ) :=
    if side i.1 i.2 then D.height ((e i.1).symm (p i.1 t)) else 0
  have hR (i : Pieces) : left i < right i := hmono i.1 Fin.castSucc_lt_succ
  have hJ (i : Pieces) : Icc (left i) (right i) ⊆ Icc (τ i.1.castSucc) (τ i.1.succ) :=
    Icc_subset_Icc ((ha i.1) ▸ (hmono i.1).monotone (Fin.zero_le i.2.castSucc))
      ((hb i.1) ▸ (hmono i.1).monotone (Fin.le_last i.2.succ))
  have hInside (i : Pieces) (hi : side i.1 i.2 = true) :
      MapsTo ((e i.1).symm ∘ p i.1) (Icc (left i) (right i)) D.annulus.image := by
    intro t ht
    have hX := hSub i.1 i.2 ht
    change ζ t ∈ (if side i.1 i.2 then D.annulus.image else Kᶜ) at hX
    simp only [hi, Bool.true_eq, ite_true] at hX
    have hEq := (hPiece i.1).2.2.2.1 (hJ i ht)
    exact hEq ▸ hX
  have hφ (i : Pieces) : ContDiffOn ℝ 1 (φ i) (Icc (left i) (right i)) := by
    cases hi : side i.1 i.2
    · simpa [φ, hi] using (contDiffOn_const (c := (0 : ℝ)))
    · simp only [φ, hi, if_true]
      exact D.contDiffOn_height_chart_path hq (e i.1) (he i.1) (qE i.1) (hCov i.1)
        (p i.1) _ ((hPiece i.1).1.mono (hJ i))
        ((hPiece i.1).2.2.1.mono_left (hJ i)) (hInside i hi)
  have hCount : ∀ z : Circle, β z ∈ D.annulus.image → D.height (β z) ∈ Ioo u v →
      ∃ (i : Pieces) (s : unitInterval), (s : ℝ) ∈ Icc (left i) (right i) ∧
        unitToCircle s = z ∧ φ i s = D.height (β z) := by
    intro z hz hHeight
    obtain ⟨s, hs⟩ := unitToCircle_surjective z
    have hn : 0 < n := by
      by_contra h
      have hn0 : n = 0 := by omega
      subst n
      exact zero_ne_one (h₀.symm.trans h₁)
    have hS : (s : ℝ) ∈ Icc (τ 0) (τ (Fin.last n)) := by rw [h₀, h₁]; exact s.2
    obtain ⟨j, hJ'⟩ := exists_mem_subdivision_interval hn τ hτ.monotone hS
    have hm : 0 < m j := by
      by_contra heq
      have hZero : m j = 0 := by omega
      have hSame : Fin.last (m j) = 0 := by rw [hZero]; rfl
      exact (hLt j).ne ((ha j).symm.trans (congrArg (θ j) hSame).symm |>.trans (hb j))
    have hSJ : (s : ℝ) ∈ Icc (θ j 0) (θ j (Fin.last (m j))) := by rwa [ha j, hb j]
    obtain ⟨k, hk⟩ := exists_mem_subdivision_interval hm (θ j) (hmono j).monotone hSJ
    have hRead : ζ (s : ℝ) = β z := by
      rw [Path.extend_extends', ContinuousMap.toBasedLoop_apply, hs]
    have hSide : side j k = true := by
      cases hh : side j k
      · have hNot := hSub j k hk
        change ζ (s : ℝ) ∈ (if side j k then D.annulus.image else Kᶜ) at hNot
        simp only [hh, Bool.false_eq_true, ite_false, hRead] at hNot
        exact False.elim (hNot ⟨hz, hHeight.1.le, hHeight.2.le⟩)
      · rfl
    refine ⟨⟨j, k⟩, s, hk, hs, ?_⟩
    change φ ⟨j, k⟩ s = _
    simp only [φ, hSide, if_true]
    rw [← hRead]
    exact congrArg D.height ((hPiece j).2.2.2.1 hJ').symm
  have hWidth := D.height_band_mul_loopInt_le β hc left right φ hR hφ hu hv hCount
  let speed (i : Fin n) (t : ℝ) := |(b i t * deriv (p i) t).re|
  have hInt (i : Fin n) : IntervalIntegrable (speed i) volume (τ i.castSucc) (τ i.succ) :=
    intervalIntegrable_flat_variation _ _ (hLt i) (hPiece i).1 (hPiece i).2.1 _ Complex.continuous_re
  have hBound (i : Pieces) : (∫ t in (left i)..(right i), |deriv (φ i) t|) ≤
      ∫ t in (left i)..(right i), speed i.1 t := by
    cases hi : side i.1 i.2
    · simp only [φ, hi, Bool.false_eq_true, ite_false, deriv_const, abs_zero, intervalIntegral.integral_zero]
      exact intervalIntegral.integral_nonneg (hR i).le (fun _ _ => abs_nonneg _)
    · apply le_of_eq
      rw [intervalIntegral.integral_of_le (hR i).le, intervalIntegral.integral_of_le (hR i).le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      have ht' := hJ i (Ioo_subset_Icc_self ht)
      have hN : Icc (τ i.1.castSucc) (τ i.1.succ) ∈ 𝓝 t :=
        mem_of_superset (Icc_mem_nhds ht.1 ht.2) (hJ i)
      have hd := ((hPiece i.1).1 t ht').contDiffAt hN
      simp only [φ, hi, if_true]
      exact D.abs_deriv_height_eq_transverse_speed hq (e i.1) (he i.1) (qE i.1) (hCov i.1)
        (hd.differentiableAt one_ne_zero) ((hPiece i.1).2.2.1 ht')
        (hInside i hi (Ioo_subset_Icc_self ht)) ((hPiece i.1).2.2.2.2 t ht')
  refine hWidth.trans ?_
  calc
    _ ≤ ∑ i : Pieces, ENNReal.ofReal (∫ t in (left i)..(right i), speed i.1 t) :=
      Finset.sum_le_sum fun i _ => ENNReal.ofReal_le_ofReal (hBound i)
    _ = ENNReal.ofReal (∑ i : Pieces, ∫ t in (left i)..(right i), speed i.1 t) := by
      rw [ENNReal.ofReal_sum_of_nonneg]
      exact fun i _ => intervalIntegral.integral_nonneg (hR i).le (fun _ _ => abs_nonneg _)
    _ = _ := by
      congr 1
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro i _
      have hi : IntervalIntegrable (speed i) volume (θ i 0) (θ i (Fin.last (m i))) := by
        rw [ha i, hb i]; exact hInt i
      simpa only [left, right, ha i, hb i] using
        sum_intervalIntegral_subdivision (θ i) (hmono i).monotone hi

end Thurston.FlatCylChart

