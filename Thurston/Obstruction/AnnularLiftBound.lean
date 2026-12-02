module

public import Thurston.Topology.FiniteAnnulusLift
public import Thurston.Topology.SerialProof
public import Thurston.Topology.ModFinite
public import Thurston.PartialMap.SplitLiftImages
public import Thurston.PartialMap.CircleLiftComponent

@[expose] public section

/-! # The serial inequality bounds reciprocal-degree sums of actual closed lifts -/

open Set Function Complex Topology LiZhongQC
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

variable {E X Y : Type*} [TopologicalSpace E] [T2Space E] [ChartedSpace ℂ E]
  [IsManifold 𝓘(ℂ) ω E] [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- The core of an embedded conformal annulus is simple. -/
theorem ConfAnnulus.core_injective (D : ConfAnnulus X) : Injective D.core := by
  intro t u h
  have hh := D.inj (D.mem_dom_of_norm D.coreRadius_mem t) (D.mem_dom_of_norm D.coreRadius_mem u) h
  have hpos := D.pos.trans D.coreRadius_mem.1
  apply Subtype.ext
  exact mul_left_cancel₀ (by exact_mod_cast hpos.ne') hh

omit [ChartedSpace ℂ E] [IsManifold 𝓘(ℂ) ω E] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] in
/-- Distinct closed lifts of a simple target cannot meet. -/
theorem ClosedCircleLiftImage.pairwiseDisjoint_range {p : E → X} (cov : IsCoveringMap p)
    {β : C(Circle, X)} (hβ : Injective β) :
    Pairwise fun C D : ClosedCircleLiftImage p β => Disjoint (range C.choose.loop) (range D.choose.loop) := by
  intro C D hne
  rw [Set.disjoint_left]
  intro x hx hx'
  have hC := range_eq_connectedComponentIn_of_simple_power cov C.choose.degree_pos hβ C.choose.projection
  have hD := range_eq_connectedComponentIn_of_simple_power cov D.choose.degree_pos hβ D.choose.projection
  have e₁ := connectedComponentIn_eq (hC ▸ hx)
  have e₂ := connectedComponentIn_eq (hD ▸ hx')
  apply hne
  apply Subtype.ext
  exact C.range_choose.symm.trans (hC.trans (e₁.trans (e₂.symm.trans (hD.symm.trans D.range_choose))))

/-- Lift a target annulus along every closed core in the specified class. The
lift annuli are disjoint, have the same marked class, and retain the exact degree. -/
theorem exists_liftAnnuli_of_target_annulus
    {p : E → X} (cov : IsCoveringMap p)
    (hp : ∀ z, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) p z)
    {A : Finset Y} (J : C(E, puncturedOpens A)) (hJi : Injective J)
    (hJh : ∀ z, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) J z)
    (α : CurveRep A) {β : C(Circle, X)} (hβ : Injective β)
    (D : ConfAnnulus X) (hD : D.HasCore β) :
    let ι := {L : ClosedCircleLiftImage p β // UnorientedHomotopic (J.comp L.choose.loop) α.loop}
    ∃ L : ι → ConfAnnulus (puncturedOpens A),
      (∀ C, (L C).HasCore α.loop) ∧
      (Pairwise fun C C' => Disjoint (L C).image (L C').image) ∧
      (∀ C, (L C).mod = D.mod * ((C.1.choose.degree : ℕ) : ℝ≥0∞)⁻¹) ∧
      ∀ C y, y ∈ (L C).image → ∃ x : E, J x = y ∧ p x ∈ D.image := by
  dsimp only
  have hD' : UnorientedHomotopic D.core β := hD
  obtain ⟨e, he⟩ := ClosedCircleLiftImage.exists_equiv_of_unorientedHomotopic
    cov hβ D.core_injective hD'.symm
  let ι := {L : ClosedCircleLiftImage p β // UnorientedHomotopic (J.comp L.choose.loop) α.loop}
  let F (C : ι) := D.radialLift cov (e C.1).choose
  let L (C : ι) := ((F C).annulus cov hp).map J hJh hJi
  have hL (C : ι) : (L C).HasCore α.loop := by
    have hc : UnorientedHomotopic (J.comp (e C.1).choose.loop) α.loop :=
      ((he C.1).2.comp_target J).symm.trans C.2
    have hh := (ContinuousMap.Homotopic.refl J).comp ((F C).annulus_core_homotopic cov hp)
    exact UnorientedHomotopic.trans (Or.inl hh) hc
  have hpair : Pairwise fun i j : ι => Disjoint (L i).image (L j).image := by
    intro C C' hne
    have hd := (F C).disjoint_annulusImage (F C') cov hp
      (ClosedCircleLiftImage.pairwiseDisjoint_range cov D.core_injective
        (fun h => hne (Subtype.ext (e.injective h))))
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hew⟩
    have hew' : (F C').terminal w = (F C).terminal z := hJi hew
    exact Set.disjoint_left.1 hd ⟨z, hz, rfl⟩ ⟨w, hw, hew'⟩
  let w (C : ι) := ((C.1.choose.degree : ℕ) : ℝ≥0∞)⁻¹
  have hmod (C : ι) : (L C).mod = D.mod * w C := by
    change ((F C).annulus cov hp).mod = _
    rw [(F C).mod_annulus cov hp, show (e C.1).choose.degree = C.1.choose.degree from (he C.1).1,
      ENNReal.ofReal_div_of_pos (by exact_mod_cast C.1.choose.degree_pos), ENNReal.ofReal_natCast,
      div_eq_mul_inv, ConfAnnulus.mod_eq]
  refine ⟨L, hL, hpair, hmod, ?_⟩
  rintro C _ ⟨z, hz, rfl⟩
  refine ⟨(F C).terminal z, rfl, ?_⟩
  rw [(F C).project_terminal hz]
  exact mem_image_of_mem D.e (D.pow_mem_dom (e C.1).choose.degree_pos hz)

/-- A target annulus gives a finite bound on the reciprocal-degree sum in a
specified essential nonperipheral punctured class. -/
theorem tsum_inv_degree_lt_top_of_target_annulus
    {p : E → X} (cov : IsCoveringMap p)
    (hp : ∀ z, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) p z)
    {A : Finset Y} {π : ℂ → Y} (hπ : MS.IsHoloDiscCover (A : Set Y) π)
    (J : C(E, puncturedOpens A)) (hJi : Injective J)
    (hJh : ∀ z, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) J z)
    (α : CurveRep A) {β : C(Circle, X)} (hβ : Injective β)
    (D : ConfAnnulus X) (hD : D.HasCore β) :
    (∑' L : {L : ClosedCircleLiftImage p β //
        UnorientedHomotopic (J.comp L.choose.loop) α.loop},
      ((L.1.choose.degree : ℕ) : ℝ≥0∞)⁻¹) < ⊤ := by
  obtain ⟨L, hL, hpair, hmod, -⟩ := exists_liftAnnuli_of_target_annulus cov hp J hJi hJh α hβ D hD
  have hbound := tsum_le_curveMod_puncturedOpens hπ L α.essential α.nonperipheral hL hpair _ hmod
  rw [ENNReal.tsum_mul_left] at hbound
  have hfin := curveMod_lt_top_puncturedOpens hπ α.loop α.essential α.nonperipheral
  by_contra! hb
  have htop := top_unique hb
  have hm : D.mod ≠ 0 := by
    rw [ConfAnnulus.mod_eq]
    exact (ENNReal.ofReal_pos.2 (div_pos (Real.log_pos ((one_lt_div D.pos).2 D.lt)) Real.two_pi_pos)).ne'
  rw [htop, ENNReal.mul_top hm] at hbound
  exact hfin.ne (top_unique hbound)

end Thurston
