module

public import Thurston.Cylinder.MaximalCylinder
public import Thurston.Cylinder.CylinderLift

@[expose] public section

/-! # A regular leaf loop lies in a finite-degree lift of a maximal cylinder -/

open Set Filter Topology LiZhongQC
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Thurston

variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- A closed leaf loop that is noncontractible upstairs and projects to a bi-infinite
trajectory lies in a finite-period lift of a maximal downstairs cylinder. -/
theorem exists_maximal_cylinder_lift_of_leaf_loop {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q)
    {G : Y → X} (hcov : IsCoveringMap G) (hG : ∀ p, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G p)
    {γ : C(I, Y)} (hloop : γ 1 = γ 0)
    (hγ : IsLeafPath (-q) fun t => G (γ (projIcc 0 1 zero_le_one t)))
    (hne : ¬ γ.HomotopicRel (ContinuousMap.const I (γ 0)) {0, 1})
    {c : C(ℝ, X)} (hc : s26v_IsTraj (-q) c) (hc₀ : c 0 = G (γ 0))
    {x : ℕ → X} {P : ℕ → Set X} (hP : IsChartPartition X x P)
    (hfin : densityArea (flatDensity q univ) ≠ ⊤) :
    ∃ (D : FlatCylChart q) (d : ℕ) (Dt : FlatCylChart (pbQD q G)),
      (∀ E : FlatCylChart q, D.F '' flatStrip D.w ⊆ E.F '' flatStrip E.w →
        E.F '' flatStrip E.w ⊆ D.F '' flatStrip D.w) ∧
      0 < d ∧ Dt.w = D.w ∧ Dt.ℓ = d * D.ℓ ∧
      (∀ z ∈ flatStrip Dt.w, G (Dt.F z) = D.F z) ∧ range γ ⊆ Dt.F '' flatStrip Dt.w := by
  have hqv : IsHolQuadDiff (-q) := Submodule.neg_mem _ hq
  let η : ℝ → X := fun t => G (γ (projIcc 0 1 zero_le_one t))
  have hηc : Continuous η := hcov.continuous.comp (γ.continuous.comp continuous_projIcc)
  have hη0 : η 0 = G (γ 0) := by simp [η]
  have hη1 : η 1 = G (γ 1) := by simp [η]
  obtain ⟨θ, hθc, hθ₀, hθ, hcases⟩ :=
    leaf_loop_dichotomy hqv hηc hγ (by rw [hη1, hloop, hη0]) hc (hc₀.trans hη0.symm)
  have hθc' : Continuous fun s : I => θ s := hθc.comp_continuous continuous_subtype_val fun s => s.2
  have hθ' (s : I) : c (θ s) = G (γ s) := by
    simpa only [η, projIcc_val] using hθ s s.2
  rcases hcases with ⟨hclose, -⟩ | ⟨hopen, hperiod⟩
  · exfalso
    apply hne
    refine (hcov.homotopicRel_iff_comp (S := ({0, 1} : Set I))
      (show ∃ t ∈ ({0, 1} : Set I), γ t = ContinuousMap.const I (γ 0) t from
        ⟨0, Or.inl rfl, rfl⟩)).2 ?_
    refine ⟨{ toFun := fun p : I × I =>
                c ((1 - (p.1 : ℝ)) * θ p.2 + (p.1 : ℝ) * θ 0)
              continuous_toFun := c.continuous.comp
                (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
                  (hθc'.comp continuous_snd)).add ((continuous_subtype_val.comp continuous_fst).mul
                    continuous_const))
              map_zero_left := fun s => ?_
              map_one_left := fun s => ?_
              prop' := fun u s hs => ?_ }⟩
    · simpa only [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero, ContinuousMap.comp_apply,
        ContinuousMap.coe_mk] using hθ' s
    · simp [hθ₀, hc₀]
    · have hθs : θ s = θ 0 := by rcases hs with rfl | rfl <;> simpa using hclose
      change c ((1 - (u : ℝ)) * θ s + (u : ℝ) * θ 0) = G (γ s)
      rw [hθs, show (1 - (u : ℝ)) * θ 0 + (u : ℝ) * θ 0 = θ 0 by ring, ← hθs]
      exact hθ' s
  · obtain ⟨E, hE, hEmax⟩ := exists_maximal_flatCylinder_of_periodic_traj hq hc
      (sub_ne_zero.mpr hopen) hperiod hP hfin
    obtain ⟨B, hB⟩ := E.exists_centered_on_trajectory hq hc (hE (mem_range_self 0))
    let D := B.toFlatCylChart hq E.hℓ
    have hD : D.F '' flatStrip D.w = E.F '' flatStrip E.w :=
      (B.toFlatCylChart_image_eq hq E.hℓ).trans hB
    let v : C(I, ℂ) := ⟨fun s => (θ s : ℂ) + (B.leftWidth : ℂ) * Complex.I, (Complex.continuous_ofReal.comp hθc').add continuous_const⟩
    have hv (s : I) : v s ∈ flatStrip D.w := by
      change 0 < ((θ s : ℂ) + (B.leftWidth : ℂ) * Complex.I).im ∧
        ((θ s : ℂ) + (B.leftWidth : ℂ) * Complex.I).im < B.leftWidth + B.rightWidth
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
        Complex.I_re, mul_one, mul_zero, add_zero, zero_add, lt_add_iff_pos_right]
      exact ⟨B.left_pos, B.right_pos⟩
    have hπ (s : I) : G (γ s) = D.F (v s) := by
      change G (γ s) = B.F ((θ s : ℂ) + B.leftWidth * Complex.I - B.leftWidth * Complex.I)
      rw [add_sub_cancel_right, B.central]
      exact (hθ' s).symm
    have hvne : v 1 ≠ v 0 := fun he => by
      apply hopen
      exact Complex.ofReal_injective (add_right_cancel he)
    obtain ⟨n, Dt, hn, hwt, hℓt, htcomp, hcontain⟩ :=
      D.exists_closed_lift_containing_loop hcov hG γ v hloop hv hπ hvne
    exact ⟨D, n, Dt, fun D' hsub => by rw [hD] at hsub ⊢; exact hEmax D' hsub,
      hn, hwt, hℓt, htcomp, hcontain⟩

end Thurston
