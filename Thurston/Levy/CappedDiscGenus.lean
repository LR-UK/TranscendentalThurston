module

public import Thurston.Topology.DiscFillingHomeomorphism
public import Thurston.Topology.GenusOfSphereFilling
public import Thurston.Topology.JordanExteriorDisc
public import TauCeti.Analysis.Normed.Module.FilledHull
public import Thurston.Levy.QuadraticDivisor
public import LiZhongQC.Lemmas.HurwitzProofChain

@[expose] public section

/-! # Genus zero when a single cap fills a disc -/

open Set Metric Function Topology TauCeti LiZhongQC
open scoped ContDiff Manifold

noncomputable section

namespace Thurston

/-- If a single closed cap fills a closed disc along its whole circle,
the filled surface has genus zero. -/
theorem hasGenus_zero_of_capping_disc
    {X : Type*} [TopologicalSpace X] [T2Space X] {K : Set X}
    (C : ClosedDiscFilling Unit X K) (f : ℂ → X)
    (hf : ContinuousOn f (closedBall 0 1)) (hfInj : InjOn f (closedBall 0 1))
    (hK : f '' closedBall 0 1 = K) (hB : f '' sphere 0 1 = C.boundary ()) :
    HasGenus X 0 := by
  obtain ⟨F, hF, hFInj, hFC, hFB⟩ :=
    exists_closed_exterior_jordan_disc (isJordanCurve_sphere 0 one_pos)
  let L : Set (OnePoint ℂ) := OnePoint.some '' closedBall (0 : ℂ) 1
  have hL : IsClosed L := ((isCompact_closedBall (0 : ℂ) 1).image OnePoint.continuous_coe).isClosed
  have hBall : closedBall (0 : ℂ) 1 \ sphere 0 1 = ball 0 1 := by
    ext z
    simp [mem_closedBall_zero_iff, mem_sphere_zero_iff_norm, mem_ball_zero_iff, lt_iff_le_and_ne]
  have hF' : F '' closedBall 0 1 = (OnePoint.some '' ball 0 1)ᶜ := by
    rw [hFC, filledHull_sphere _ (by norm_num : (0 : ℝ) ≤ 1), hBall]
  have hOverlap : L ∩ (F '' closedBall 0 1) = F '' sphere 0 1 := by
    rw [hF', hFB]
    change OnePoint.some '' closedBall (0 : ℂ) 1 \ OnePoint.some '' ball 0 1 = _
    rw [← OnePoint.coe_injective.injOn.image_sdiff_subset ball_subset_closedBall,
      closedBall_sdiff_ball]
  let D : ClosedDiscFilling Unit (OnePoint ℂ) L :=
    { chart := fun _ => F
      continuous := fun _ => hF.continuousOn
      injective_disc := fun _ => hFInj.injOn
      core_closed := hL
      disjoint_discs := fun _ _ h => (h (Subsingleton.elim _ _)).elim
      overlap := fun _ => hOverlap
      cover := by
        apply eq_univ_of_forall
        intro x
        by_cases hx : x ∈ OnePoint.some '' ball (0 : ℂ) 1
        · exact Or.inl (image_mono ball_subset_closedBall hx)
        · exact Or.inr (mem_iUnion.2 ⟨(), hF'.symm ▸ hx⟩) }
  let a := compactChartHomeomorph (isCompact_closedBall (0 : ℂ) 1) hf hfInj
  let b := compactChartHomeomorph (isCompact_closedBall (0 : ℂ) 1)
    OnePoint.continuous_coe.continuousOn OnePoint.coe_injective.injOn
  let e : K ≃ₜ L := (Homeomorph.setCongr hK.symm).trans (a.symm.trans b)
  have hMatch (i : Unit) (x : K) : (x : X) ∈ C.boundary i ↔ (e x : OnePoint ℂ) ∈ D.boundary i := by
    cases i
    let z : ↥(closedBall (0 : ℂ) 1) := a.symm ((Homeomorph.setCongr hK.symm) x)
    have hzf : f z = (x : X) := congrArg Subtype.val
      (a.apply_symm_apply ((Homeomorph.setCongr hK.symm) x))
    rw [← hB, show D.boundary () = OnePoint.some '' sphere 0 1 from hFB]
    change (x : X) ∈ f '' sphere 0 1 ↔ OnePoint.some (z : ℂ) ∈ OnePoint.some '' sphere 0 1
    constructor
    · rintro ⟨w, hw, hwEq⟩
      have h := hfInj (sphere_subset_closedBall hw) z.2 (hwEq.trans hzf.symm)
      exact mem_image_of_mem _ (h ▸ hw)
    · rintro ⟨w, hw, hwEq⟩
      have h := OnePoint.coe_injective hwEq
      exact ⟨z, h ▸ hw, hzf⟩
  obtain ⟨E, -⟩ := exists_homeomorph_of_closed_disc_fillings C D e hMatch
  exact hasGenus_zero_of_homeomorph_onePoint_complex E

/-- A genus-zero topological witness fixes the analytic genus used in
the canonical divisor formula. -/
theorem analytic_genus_zero_of_hasGenus_zero
    {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X] [CompactSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] (hG : HasGenus X 0) : genus X = 0 := by
  obtain ⟨K, hK, hD⟩ := h77d_exists_canonical_degree_analytic (S := X)
  have h := deg_canonical hG hK
  omega

end Thurston
