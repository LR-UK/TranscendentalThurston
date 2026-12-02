module

public import Thurston.Levy.CapFundamentalGroup
public import Mathlib.Analysis.Convex.PathConnected
public import TauCeti.AlgebraicTopology.FundamentalGroup.PuncturedStarConvex

@[expose] public section

/-! # Fundamental groups of discs attached along outer annuli -/

open Set Function Metric Topology

noncomputable section

namespace Thurston

/-- An open annulus of positive width around the closed unit disc is
path connected. -/
theorem isPathConnected_outer_annulus {r : ℝ} (hr : 1 < r) :
    IsPathConnected (ball (0 : ℂ) r \ closedBall 0 1) := by
  let P := Ioo (1 : ℝ) r ×ˢ (univ : Set Circle)
  let F : ℝ × Circle → ℂ := fun a => a.1 • (a.2 : ℂ)
  have hF : Continuous F := continuous_fst.smul (continuous_subtype_val.comp continuous_snd)
  have hP : IsPathConnected P := ((convex_Ioo 1 r).isPathConnected (nonempty_Ioo.2 hr)).prod isPathConnected_univ
  have he : F '' P = ball (0 : ℂ) r \ closedBall 0 1 := by
    ext z
    constructor
    · rintro ⟨⟨s, u⟩, ⟨hs, hu⟩, rfl⟩
      have hspos : 0 < s := zero_lt_one.trans hs.1
      have hnorm : ‖F (s, u)‖ = s := by
        simp [F, Real.norm_eq_abs, abs_of_pos hspos]
      exact ⟨mem_ball_zero_iff.2 (hnorm.symm ▸ hs.2),
        fun h => hs.1.not_ge (hnorm ▸ mem_closedBall_zero_iff.1 h)⟩
    · rintro ⟨hz, hzi⟩
      have hz₁ : 1 < ‖z‖ := lt_of_not_ge (hzi ∘ mem_closedBall_zero_iff.2)
      have hpos : 0 < ‖z‖ := zero_lt_one.trans hz₁
      let u : Circle := ⟨‖z‖⁻¹ • z, by
        change ‖z‖⁻¹ • z ∈ sphere (0 : ℂ) 1
        apply mem_sphere_zero_iff_norm.2
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hpos), inv_mul_cancel₀ hpos.ne']⟩
      refine ⟨(‖z‖, u), ⟨⟨hz₁, mem_ball_zero_iff.1 hz⟩, mem_univ _⟩, ?_⟩
      change ‖z‖ • (‖z‖⁻¹ • z) = z
      rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  rw [← he]
  exact hP.image hF

/-- The inclusion of an outer annulus into the same disc with its
centre punctured surjects on fundamental groups at a point in the
annulus. A concentric circle in the annulus generates the target. -/
theorem exists_surjective_fundamentalGroup_punctured_cap_collar {r : ℝ} (hr : 1 < r) :
    ∃ x : ↥(ball (0 : ℂ) r \ closedBall 0 1),
      Surjective (FundamentalGroup.map (ContinuousMap.inclusion
        (show ball (0 : ℂ) r \ closedBall 0 1 ⊆ ball 0 r \ {0} from fun _ hz =>
          ⟨hz.1, fun h => hz.2 (by simpa [Set.mem_singleton_iff.1 h])⟩)) x) := by
  obtain ⟨ρ, hρ, hρr⟩ := exists_between hr
  have hρpos : 0 < ρ := zero_lt_one.trans hρ
  let A := ball (0 : ℂ) r \ closedBall 0 1
  let V := ball (0 : ℂ) r \ {0}
  have hAV : A ⊆ V := fun _ hz => ⟨hz.1, fun h => hz.2 (by simpa [Set.mem_singleton_iff.1 h])⟩
  have hSA : sphere (0 : ℂ) ρ ⊆ A := fun z hz =>
    ⟨sphere_subset_ball hρr hz, fun h => hρ.not_ge
      ((mem_sphere_zero_iff_norm.1 hz) ▸ mem_closedBall_zero_iff.1 h)⟩
  let i : C(A, V) := ContinuousMap.inclusion hAV
  let j : C(↥(sphere (0 : ℂ) ρ), A) := ContinuousMap.inclusion hSA
  let W := (convex_ball (0 : ℂ) r).starConvex (mem_ball_self (zero_lt_one.trans hr))
  let S := W.sphereHomotopyEquiv hρpos (sphere_subset_ball hρr)
  have he : i.comp j = S.toFun := by
    ext z
    change ((i.comp j) z : ℂ) = (S z : ℂ)
    rw [StarConvex.coe_sphereHomotopyEquiv_apply]
    rfl
  let z : sphere (0 : ℂ) ρ := ⟨(ρ : ℂ), mem_sphere_zero_iff_norm.2 (by simpa [abs_of_pos hρpos])⟩
  have hsurj : Surjective (FundamentalGroup.map (i.comp j) z) := by
    rw [he]
    exact (S.fundamentalGroup_map_bijective z).2
  rw [FundamentalGroup.map_comp] at hsurj
  exact ⟨j z, Function.Surjective.of_comp hsurj⟩

/-- A smaller concentric punctured disc already supplies all the
monodromy of the larger one. A circle in the smaller disc gives
a common generator based at the same point. -/
theorem exists_surjective_fundamentalGroup_punctured_ball_inclusion
    {r R : ℝ} (hr : 0 < r) (hR : r ≤ R) :
    ∃ x : ↥(ball (0 : ℂ) r \ {0}),
      Surjective (FundamentalGroup.map (ContinuousMap.inclusion
        (show ball (0 : ℂ) r \ {0} ⊆ ball 0 R \ {0} from
          fun _ hz => ⟨ball_subset_ball hR hz.1, hz.2⟩)) x) := by
  obtain ⟨ρ, hρ, hρr⟩ := exists_between hr
  let A := ball (0 : ℂ) r \ {0}
  let B := ball (0 : ℂ) R \ {0}
  let i : C(A, B) := ContinuousMap.inclusion fun _ hz => ⟨ball_subset_ball hR hz.1, hz.2⟩
  have hSphere : sphere (0 : ℂ) ρ ⊆ A := by
    intro z hz
    refine ⟨sphere_subset_ball hρr hz, ?_⟩
    rintro rfl
    rw [mem_sphere, dist_self] at hz
    exact hρ.ne' hz.symm
  let j : C(↥(sphere (0 : ℂ) ρ), A) := ContinuousMap.inclusion hSphere
  let W := (convex_ball (0 : ℂ) R).starConvex (mem_ball_self (hr.trans_le hR))
  let S := W.sphereHomotopyEquiv hρ (sphere_subset_ball (hρr.trans_le hR))
  have he : i.comp j = S.toFun := by
    ext z
    change ((i.comp j) z : ℂ) = (S z : ℂ)
    rw [StarConvex.coe_sphereHomotopyEquiv_apply]
    rfl
  let z : sphere (0 : ℂ) ρ := ⟨(ρ : ℂ), mem_sphere_zero_iff_norm.2 (by simpa using hρ.le)⟩
  have hsurj : Surjective (FundamentalGroup.map (i.comp j) z) := by
    rw [he]
    exact (S.fundamentalGroup_map_bijective z).2
  rw [FundamentalGroup.map_comp] at hsurj
  exact ⟨j z, Function.Surjective.of_comp hsurj⟩

end Thurston
