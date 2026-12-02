module

public import Thurston.Teichmuller.LZBridge2
public import Thurston.Teichmuller.PullbackMap
public import LiZhongQC.Lemmas.FiniteTypeTeichSpace
public import Mathlib.Topology.Sequences
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-! # `Teich(S, A)` is a proper metric space (bridge step B5)

Throughout, `(g, |A|, 0)` is non-exceptional (the paper's `2g - 2 + |A| > 0`).

* `toLZTeich`: the map `[X, φ] ↦ [X ∖ φ(A), φ|]` to Li–Zhong's Teichmüller space. It is a
  bijection (`toLZTeich_surjective`, B5a) and an isometry (`Teich.dist_eq_teichDistanceFT`, B4).
* `TeichM S A hg hex`: `Teich(S, A)` with the Teichmüller metric (`MetricSpace`; separation is
  `equiv_of_teichDist_eq_zero`).
* `TeichM.properSpace`: closed balls are compact.
  - About the base point this uses Li–Zhong's deformation chart `Φ` from the unit ball
    (`s82td_deformation_chart`) and the radial formula `d(o, Φ v) = ½ log ((1+‖v‖)/(1-‖v‖))`
    (`ft_radial_distance`), so `d(o, Φ v) ≤ R` forces `‖v‖ ≤ tanh R` (`ft_ball_bound`).
  - It also uses parameter-to-metric continuity (`s82td_param_to_metric`).
  - Every other closed ball is a closed subset of a large ball about the base point.
-/

universe u

open Set Filter Topology LiZhongQC Metric
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

open LZBridge MarkedStructure

variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S} {g : ℕ}

/-- The map to Li–Zhong's finite-type Teichmüller space. -/
def toLZTeich (hg : HasGenus S g) :
    Teich S (A : Set S) → TeichSpaceFiniteType (puncturedOpens A) g A.card 0 :=
  Quotient.lift (fun m => Quot.mk _ (m.toLZ A hg)) fun _ _ hab => Quot.sound (hab.toLZ hg)

theorem toLZTeich_mk (hg : HasGenus S g) (m : MarkedStructure S) :
    toLZTeich hg (Quotient.mk _ m : Teich S (A : Set S)) = Quot.mk _ (m.toLZ A hg) := rfl

theorem Teich.dist_eq_teichDistanceFT (hg : HasGenus S g) (hex : ¬ IsExceptionalType g A.card 0)
    (X Y : Teich S (A : Set S)) :
    Teich.dist (A : Set S) X Y = teichDistanceFT (toLZTeich hg X) (toLZTeich hg Y) := by
  induction X using Quotient.inductionOn with
  | h m₁ =>
  induction Y using Quotient.inductionOn with
  | h m₂ => exact teichDist_eq_teichDistanceFT hg hex m₁ m₂

theorem toLZTeich_surjective (hg : HasGenus S g) :
    Function.Surjective (toLZTeich (A := A) hg) := by
  intro q
  induction q using Quot.ind with
  | mk B =>
    obtain ⟨m, hm⟩ := exists_toLZ_equiv hg B
    exact ⟨Quotient.mk _ m, Quot.sound hm⟩

theorem Teich.eq_of_dist_eq_zero (hg : HasGenus S g) (hex : ¬ IsExceptionalType g A.card 0)
    {X Y : Teich S (A : Set S)} (h : Teich.dist (A : Set S) X Y = 0) : X = Y := by
  induction X using Quotient.inductionOn with
  | h m₁ =>
  induction Y using Quotient.inductionOn with
  | h m₂ => exact Quotient.sound (equiv_of_teichDist_eq_zero hg hex h)

theorem Teich.dist_self' (X : Teich S (A : Set S)) : Teich.dist (A : Set S) X X = 0 := by
  induction X using Quotient.inductionOn with
  | h m => exact teichDist_self m

theorem Teich.dist_comm' (X Y : Teich S (A : Set S)) :
    Teich.dist (A : Set S) X Y = Teich.dist (A : Set S) Y X := by
  induction X using Quotient.inductionOn with
  | h m₁ =>
  induction Y using Quotient.inductionOn with
  | h m₂ => exact teichDist_comm m₁ m₂

theorem Teich.dist_triangle' (X Y Z : Teich S (A : Set S)) :
    Teich.dist (A : Set S) X Z ≤ Teich.dist (A : Set S) X Y + Teich.dist (A : Set S) Y Z := by
  induction X using Quotient.inductionOn with
  | h m₁ =>
  induction Y using Quotient.inductionOn with
  | h m₂ =>
  induction Z using Quotient.inductionOn with
  | h m₃ => exact teichDist_triangle m₁ m₂ m₃

/-- `Teich(S, A)` with its Teichmüller metric (non-exceptional type). -/
def TeichM (S : Type u) [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] (A : Finset S) {g : ℕ} (_hg : HasGenus S g)
    (_hex : ¬ IsExceptionalType g A.card 0) : Type (u + 1) :=
  Teich S (A : Set S)

namespace TeichM

variable (hg : HasGenus S g) (hex : ¬ IsExceptionalType g A.card 0)

instance : MetricSpace (TeichM S A hg hex) where
  dist := Teich.dist (A : Set S)
  dist_self := Teich.dist_self'
  dist_comm := Teich.dist_comm'
  dist_triangle := Teich.dist_triangle'
  eq_of_dist_eq_zero := Teich.eq_of_dist_eq_zero hg hex

theorem dist_def (X Y : TeichM S A hg hex) : dist X Y = Teich.dist (A : Set S) X Y := rfl

/-- **Closed balls about the base point are compact.** -/
theorem isCompact_closedBall_base :
    ∃ o : TeichM S A hg hex, ∀ R : ℝ, IsCompact (closedBall o R) := by
  classical
  set F₀ := baseStructure S A hg with hF₀
  obtain ⟨e, Φ, R1, R2, R3, R4⟩ := s82td_deformation_chart hex F₀
  have R5 := s82td_param_to_metric hex F₀ e Φ R3 R4
  let Ψ : TeichM S A hg hex → TeichSpaceFiniteType (puncturedOpens A) g A.card 0 :=
    toLZTeich (A := A) hg
  have hΨs : Function.Surjective Ψ := toLZTeich_surjective (A := A) hg
  obtain ⟨o, ho⟩ := hΨs (Φ 0)
  refine ⟨o, fun R => ?_⟩
  have hdist : ∀ X Y : TeichM S A hg hex, dist X Y = teichDistanceFT (Ψ X) (Ψ Y) := fun X Y =>
    Teich.dist_eq_teichDistanceFT hg hex X Y
  refine IsSeqCompact.isCompact fun x hx => ?_
  -- the chart parameters of the sequence
  have hv : ∀ n, ∃ v ∈ ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ (admissibleQDInterior F₀)))) 1,
      Φ v = Ψ (x n) := fun n => R2 _
  choose v hvb hvx using hv
  set t := (Real.exp (2 * R) - 1) / (Real.exp (2 * R) + 1) with ht
  have ht1 : t < 1 := by
    rw [ht, div_lt_one (by positivity)]; linarith
  have hvt : ∀ n, ‖v n‖ ≤ t := by
    intro n
    by_cases h0 : v n = 0
    · rw [h0, norm_zero, ht]
      have : (1 : ℝ) ≤ Real.exp (2 * R) := by
        have hR : 0 ≤ R := by
          have := hx n
          rw [mem_closedBall] at this
          linarith [dist_nonneg (x := x n) (y := o)]
        exact Real.one_le_exp (by linarith)
      exact div_nonneg (by linarith) (by positivity)
    · obtain ⟨A', f, q, q', k, hA', hhom, hq, hk0, hk1, hvk, -⟩ := R4 (v n) (hvb n) h0
      have hrad := ft_radial_distance hex F₀ A' f hq hhom
      have hle : (1 / 2) * Real.log ((1 + k) / (1 - k)) ≤ R := by
        rw [← hrad, hA', hvx n, ← R3, ← ho, ← hdist, dist_comm]
        exact mem_closedBall.1 (hx n)
      rw [hvk]
      exact ft_ball_bound hk0.le hk1 hle
  -- a convergent subsequence of parameters
  obtain ⟨w, hw, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded (isBounded_closedBall (x := 0) (r := t))
    (fun n => mem_closedBall_zero_iff.2 (hvt n))
  have hw1 : w ∈ ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ (admissibleQDInterior F₀)))) 1 := by
    rw [closure_closedBall] at hw
    exact mem_ball_zero_iff.2 (lt_of_le_of_lt (mem_closedBall_zero_iff.1 hw) ht1)
  obtain ⟨y, hy⟩ := hΨs (Φ w)
  have hconv : Tendsto (fun j => x (φ j)) atTop (𝓝 y) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have := R5 w hw1 (fun j => v (φ j)) (fun j => hvb (φ j)) hlim
    refine this.congr fun j => ?_
    rw [hdist, hvx, hy]
  refine ⟨y, ?_, φ, hφ, hconv⟩
  exact isClosed_closedBall.mem_of_tendsto hconv (Eventually.of_forall fun j => hx (φ j))

/-- **`Teich(S, A)` is a proper metric space.** -/
instance properSpace : ProperSpace (TeichM S A hg hex) := by
  obtain ⟨o, ho⟩ := isCompact_closedBall_base hg hex
  refine ProperSpace.of_isCompact_closedBall_of_le 0 fun x r _ => ?_
  exact (ho (r + dist x o)).of_isClosed_subset isClosed_closedBall
    (closedBall_subset_closedBall' (le_refl _))

end TeichM

end Thurston

end
