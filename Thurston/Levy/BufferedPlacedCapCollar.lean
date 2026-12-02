module

public import Thurston.Levy.PuncturedEndAtlas
public import Thurston.Levy.PuncturedCapCircle
public import Thurston.Levy.PuncturedCoreBoundary

@[expose] public section

/-! # Buffered puncture collars inside the larger cuts -/

open Set Function Metric Topology TauCeti LiZhongQC
open scoped ContDiff Manifold
noncomputable section
namespace Thurston

/-- The chosen cap circle has an open conformal collar in the larger
cut. Its image under any fixed positive power lies in the interior of
a compact base punctured collar. -/
theorem exists_buffered_cap_collar_inside_cut
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    (D : PuncturedEndAtlas X) (t : D.Index → ℝ) (ht : ∀ i, 0 < t i) (ht₁ : ∀ i, t i < 1)
    (i : D.Index) {r : ℝ} (htr : t i < r) (hr₁ : r < 1)
    {d : ℕ} (hd : 0 < d) :
    let e := puncturedEndChart D.cap D.embedding i
    let K := (⋃ j, D.cap j '' {z | ‖(z : ℂ)‖ < t j})ᶜ
    ∃ U L : Set ℂ, IsOpen U ∧ U ⊆ unitDiscPuncturedOpen ∧ IsCompact L ∧
      L ⊆ unitDiscPuncturedOpen ∧
      MapsTo (fun z : ℂ => z ^ d) U (interior L) ∧
      MapsTo e.symm U (interior K) ∧
      MapsTo (fun z : Circle => (r : ℂ) * (z : ℂ)) univ U ∧
      ∀ z ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e.symm z := by
  intro e K
  let : Finite D.Index := D.index_finite
  let : T2Space (PunctureFilling D.cap) := D.hausdorff_filling
  let u := (r + 1) / 2
  have hru : r < u := by dsimp [u]; linarith
  have hu : u < 1 := by dsimp [u]; linarith
  have ht₀ : 0 < t i := ht i
  have hu₀ : 0 < u := ht₀.trans (htr.trans hru)
  let U := annulus (t i) u
  let v := (t i) ^ d / 2
  let w := (u ^ d + 1) / 2
  have hv : 0 < v := half_pos (pow_pos ht₀ d)
  have hw₁ : w < 1 := by
    have h : u ^ d < 1 := by simpa only [one_pow] using pow_lt_pow_left₀ hu hu₀.le hd.ne'
    dsimp [w]
    linarith
  let L := closedBall (0 : ℂ) w ∩ {z : ℂ | v ≤ ‖z‖}
  have hL : IsCompact L := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hU : IsOpen U := isOpen_annulus _ _
  have hP (z : ℂ) (hz₀ : 0 < ‖z‖) (hz₁ : ‖z‖ < 1) : z ∈ (unitDiscPuncturedOpen : Set ℂ) :=
    ⟨mem_ball_zero_iff.2 hz₁, norm_pos_iff.1 hz₀⟩
  have hUsub : U ⊆ (unitDiscPuncturedOpen : Set ℂ) := fun z hz => hP z (ht₀.trans hz.1) (hz.2.trans hu)
  have hLsub : L ⊆ (unitDiscPuncturedOpen : Set ℂ) :=
    fun z hz => hP z (hv.trans_le hz.2) ((mem_closedBall_zero_iff.1 hz.1).trans_lt hw₁)
  have hLopen : annulus v w ⊆ interior L := by
    apply interior_maximal _ (isOpen_annulus _ _)
    exact fun z hz => ⟨mem_closedBall_zero_iff.2 hz.2.le, hz.1.le⟩
  refine ⟨U, L, hU, hUsub, hL, hLsub, ?_, ?_, ?_, ?_⟩
  · intro z hz
    apply hLopen
    change v < ‖z ^ d‖ ∧ ‖z ^ d‖ < w
    rw [norm_pow]
    have hT := pow_lt_pow_left₀ hz.1 ht₀.le hd.ne'
    have hU := pow_lt_pow_left₀ hz.2 (ht₀.trans hz.1).le hd.ne'
    have hu' : u ^ d < 1 := by simpa only [one_pow] using pow_lt_pow_left₀ hu hu₀.le hd.ne'
    exact ⟨(half_lt_self (pow_pos ht₀ d)).trans hT, hU.trans (by dsimp [w]; linarith)⟩
  · intro z hz
    let z₀ : unitDiscPuncturedOpen := ⟨z, hUsub hz⟩
    have he : e.symm z = D.cap i z₀ := puncturedEndChart_symm _ _ _ z₀
    rw [he, (interior_frontier_core_of_punctured_caps D.cap D.embedding D.disjoint t ht ht₁).1]
    intro hc
    obtain ⟨j, w, hw, hEq⟩ := mem_iUnion.1 hc
    by_cases hij : i = j
    · subst j
      have he := (D.embedding i).injective hEq
      change ‖(w : ℂ)‖ ≤ t i at hw
      rw [he] at hw
      exact (not_le_of_gt hz.1) hw
    · exact Set.disjoint_left.1 (D.disjoint hij) (mem_range_self z₀) ⟨w, hEq⟩
  · intro z _
    change t i < ‖(r : ℂ) * (z : ℂ)‖ ∧ ‖(r : ℂ) * (z : ℂ)‖ < u
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ht₀.trans htr).le, Circle.norm_coe, mul_one]
    exact ⟨htr, hru⟩
  · intro z hz
    apply mdifferentiableAt_symm_of_mem_maximalAtlas
      (IsManifold.maximalAtlas_subset_of_le (by simp) (D.holomorphic i))
    rw [puncturedEndChart_target]
    exact hUsub hz

end Thurston

