module

public import Thurston.Teichmuller.LZProper

@[expose] public section

/-! # Area normalization in differential coordinates -/

open Set Filter Function Topology LiZhongQC
open scoped Manifold ContDiff ENNReal BigOperators

noncomputable section

namespace Thurston

universe u

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [T2Space X] [ConnectedSpace X] [SecondCountableTopology X]

/-- An admissible differential in the finite-type Teichmüller model
has finite absolute quadratic area. -/
theorem quadDiffNorm_ne_top_of_admissible
    {g n m : ℕ} (F : FiniteTypeStructure X g n m) (hex : ¬ IsExceptionalType g n m)
    {q : X → ℂ → ℂ} (hq : q ∈ admissibleQDInterior F) : quadDiffNorm q ≠ ⊤ := by
  by_cases hq₀ : q = 0
  · letI : Nonempty X := ConnectedSpace.toNonempty
    rw [hq₀, ft_quadDiffNorm_zero]
    exact ENNReal.zero_ne_top
  · obtain ⟨M, r, hm⟩ := s82td_realize hex F hq hq₀
      (show 0 < (1 / 2 : ℝ) by norm_num) (by norm_num)
    exact ((s82cmp_core_all hex F M.X M.marking hm.2.qc hm
      (by norm_num) (ContinuousMap.Homotopic.refl _)).1).ne

variable {d : ℕ} (Q : Submodule ℝ (X → ℂ → ℂ))
  (e : Q ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
  (hQ : ∀ q ∈ Q, IsHolQuadDiff q)
  (hfin : ∀ q ∈ Q, quadDiffNorm q ≠ ⊤)

include hQ hfin

/-- Absolute quadratic area is Lipschitz in any finite linear
coordinates on a space of finite-area holomorphic differentials. -/
theorem lipschitz_quadDiffNorm_toReal :
    LipschitzWith (∑ i : Fin d, quadDiffNorm (e.symm (EuclideanSpace.single i (1 : ℝ))).1).toReal.toNNReal
      (fun v => (quadDiffNorm (e.symm v).1).toReal) := by
  letI : Nonempty X := ConnectedSpace.toNonempty
  obtain ⟨x, P, hP, -⟩ := ft_exists_chartPartition (S := X) (fun p => (chartAt ℂ p).source)
    (fun p => (chartAt ℂ p).open_source) (fun p => mem_chart_source ℂ p) (fun _ => subset_rfl)
  let C := ∑ i : Fin d, quadDiffNorm (e.symm (EuclideanSpace.single i (1 : ℝ))).1
  have hC : C ≠ ⊤ := ENNReal.sum_ne_top.2 fun i _ => hfin _ (e.symm _).2
  have hLe (v w : EuclideanSpace ℝ (Fin d)) :
      (quadDiffNorm (e.symm v).1).toReal ≤
        (quadDiffNorm (e.symm w).1).toReal + C.toReal * ‖v - w‖ := by
    have h := ft_key Q hQ e hP (e.symm v) (e.symm w)
    rw [← map_sub, LinearEquiv.apply_symm_apply] at h
    have hh := ENNReal.toReal_mono (ENNReal.add_ne_top.2
      ⟨hfin _ (e.symm w).2, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC⟩) h
    rw [ENNReal.toReal_add (hfin _ (e.symm w).2) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _)] at hh
    linarith
  refine LipschitzWith.of_dist_le_mul fun v w => ?_
  change dist ((quadDiffNorm (e.symm v).1).toReal) ((quadDiffNorm (e.symm w).1).toReal) ≤
    (C.toReal.toNNReal : ℝ) * dist v w
  rw [Real.coe_toNNReal _ ENNReal.toReal_nonneg, Real.dist_eq, dist_eq_norm, abs_le]
  have hv := hLe v w
  have hw := hLe w v
  rw [norm_sub_rev w] at hw
  constructor <;> linarith

/-- The positive scalar dividing a nonzero differential by its area
varies continuously and gives a unit-area representative. -/
theorem continuous_unit_area_coordinates :
    ContinuousOn (fun v => (quadDiffNorm (e.symm v).1).toReal⁻¹ • v) ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d)))
    ∧ ∀ v : EuclideanSpace ℝ (Fin d), v ≠ 0 →
      quadDiffNorm (e.symm ((quadDiffNorm (e.symm v).1).toReal⁻¹ • v)).1 = 1 := by
  have hA (v : EuclideanSpace ℝ (Fin d)) (hv : v ≠ 0) :
      0 < (quadDiffNorm (e.symm v).1).toReal := by
    have hn : (e.symm v).1 ≠ 0 := by
      intro h
      apply hv
      have he : e.symm v = 0 := Subtype.ext h
      exact e.symm.injective (he.trans e.symm.map_zero.symm)
    exact ENNReal.toReal_pos (s26_quadDiffNorm_pos (hQ _ (e.symm v).2) hn) (hfin _ (e.symm v).2)
  constructor
  · have hc : ContinuousOn (fun v => (quadDiffNorm (e.symm v).1).toReal)
        ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))) :=
      (lipschitz_quadDiffNorm_toReal Q e hQ hfin).continuous.continuousOn
    exact (hc.inv₀ fun v hv => (hA v hv).ne').smul continuous_id.continuousOn
  · intro v hv
    let q := e.symm v
    let a := (quadDiffNorm q.1).toReal
    have ha : 0 < a := hA v hv
    have hEq : (e.symm (a⁻¹ • v)).1 = ((a⁻¹ : ℝ) : ℂ) • q.1 := by
      rw [e.symm.map_smul]
      rfl
    change quadDiffNorm (e.symm (a⁻¹ • v)).1 = 1
    rw [hEq, s82cmp_quadDiffNorm_smul _ (inv_pos.2 ha)]
    have he : ENNReal.ofReal a = quadDiffNorm q.1 := ENNReal.ofReal_toReal (hfin _ q.2)
    rw [← he, ← ENNReal.ofReal_mul (inv_nonneg.2 ha.le), inv_mul_cancel₀ ha.ne', ENNReal.ofReal_one]

/-- The unit-area differentials form a compact set in finite linear
coordinates. It is the continuous image of the Euclidean unit sphere
under positive area normalization. -/
theorem isCompact_unit_area_coordinates :
    IsCompact {v : EuclideanSpace ℝ (Fin d) | quadDiffNorm (e.symm v).1 = 1} := by
  let V := EuclideanSpace ℝ (Fin d)
  let normArea (v : V) := (quadDiffNorm (e.symm v).1).toReal⁻¹ • v
  letI : Nonempty X := ConnectedSpace.toNonempty
  have hS : Metric.sphere (0 : V) 1 ⊆ ({0}ᶜ : Set V) := by
    intro v hv
    have hv' : ‖v‖ = 1 := by simpa only [dist_zero_right] using Metric.mem_sphere.1 hv
    exact fun hz => by simp [Set.mem_singleton_iff.1 hz] at hv'
  obtain ⟨hc, hUnit⟩ := continuous_unit_area_coordinates Q e hQ hfin
  have hImage : normArea '' Metric.sphere (0 : V) 1 = {v : V | quadDiffNorm (e.symm v).1 = 1} := by
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact hUnit v (hS hv)
    · intro hw
      have hw' : quadDiffNorm (e.symm w).1 = 1 := hw
      have hw₀ : w ≠ 0 := by
        intro h
        rw [h, e.symm.map_zero] at hw'
        change quadDiffNorm (0 : X → ℂ → ℂ) = 1 at hw'
        rw [ft_quadDiffNorm_zero] at hw'
        exact zero_ne_one hw'
      have hp : 0 < ‖w‖ := norm_pos_iff.2 hw₀
      let v := ‖w‖⁻¹ • w
      have hv : v ∈ Metric.sphere (0 : V) 1 := by
        rw [Metric.mem_sphere, dist_zero_right]
        change ‖‖w‖⁻¹ • w‖ = _
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hp.le), inv_mul_cancel₀ hp.ne']
      refine ⟨v, hv, ?_⟩
      have hV : (e.symm v).1 = ((‖w‖⁻¹ : ℝ) : ℂ) • (e.symm w).1 := by
        change (e.symm (‖w‖⁻¹ • w)).1 = _
        rw [e.symm.map_smul]
        rfl
      have ha : (quadDiffNorm (e.symm v).1).toReal = ‖w‖⁻¹ := by
        rw [hV, s82cmp_quadDiffNorm_smul _ (inv_pos.2 hp), hw', mul_one,
          ENNReal.toReal_ofReal (inv_nonneg.2 hp.le)]
      change (quadDiffNorm (e.symm v).1).toReal⁻¹ • v = w
      rw [ha, inv_inv]
      change ‖w‖ • (‖w‖⁻¹ • w) = w
      rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
  rw [← hImage]
  exact (isCompact_sphere (0 : V) 1).image_of_continuousOn (hc.mono hS)

end Thurston
