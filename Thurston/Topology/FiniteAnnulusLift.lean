module

public import Thurston.Topology.RadialAnnulusLift

@[expose] public section

/-! # Holomorphic annular extensions of finite closed core lifts -/

open Set Function Filter Complex Topology LiZhongQC
open scoped Manifold ContDiff unitInterval ENNReal

noncomputable section

namespace Thurston.ConfAnnulus.RadialLift

variable {Y X : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
  [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  {p : Y → X} {D : ConfAnnulus X} {L M : ClosedCircleLift p D.core}

open ConfAnnulus

/-- The terminal map, with a fixed fallback value outside its round annulus. -/
def terminal (F : D.RadialLift L) (z : ℂ) : Y := by
  classical
  exact if hz : z ∈ D.rootDomain L.degree then F.F (1, ⟨z, hz⟩) else L.loop 1

theorem terminal_eq (F : D.RadialLift L) {z : ℂ} (hz : z ∈ D.rootDomain L.degree) :
    F.terminal z = F.F (1, ⟨z, hz⟩) := by
  classical
  simp [terminal, hz]

theorem continuousOn_terminal (F : D.RadialLift L) :
    ContinuousOn F.terminal (D.rootDomain L.degree) := by
  apply continuousOn_iff_continuous_domRestrict.2
  exact (show Continuous (fun z : D.rootDomain L.degree => F.F (1, z)) by fun_prop).congr
    (fun z => (F.terminal_eq z.2).symm)

theorem project_terminal (F : D.RadialLift L) {z : ℂ} (hz : z ∈ D.rootDomain L.degree) :
    p (F.terminal z) = D.e (z ^ L.degree) := by
  rw [F.terminal_eq hz]
  exact F.project_end ⟨z, hz⟩

/-- The terminal map is injective and holomorphic on the source annulus. -/
def annulus (F : D.RadialLift L) (cov : IsCoveringMap p)
    (hpd : ∀ y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) p y) : ConfAnnulus Y := by
  refine ⟨rootRadius D.r₁ L.degree, rootRadius D.r₂ L.degree, rootRadius_pos D.r₁ D.pos L.degree,
    rootRadius_lt D.pos D.lt L.degree_pos, F.terminal, ?_, ?_⟩
  · intro z hz w hw he
    rw [F.terminal_eq hz, F.terminal_eq hw] at he
    exact congrArg Subtype.val (F.injective_end cov he)
  · intro z hz
    have hloc (y : Y) : ∃ U ∈ 𝓝 y, InjOn p U := by
      obtain ⟨e, hy, he⟩ := cov.isLocalHomeomorph y
      exact ⟨e.source, e.open_source.mem_nhds hy, he ▸ e.injOn⟩
    obtain ⟨s, hsd, hsp, -⟩ := MS.exists_holomorphic_localInverse
      (Eventually.of_forall hpd) (hloc (F.terminal z))
    have hzn := (D.isOpen_rootDomain L.degree).mem_nhds hz
    let g : ℂ → X := fun w => D.e (w ^ L.degree)
    have hg : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g z :=
      (D.holo _ (D.pow_mem_dom L.degree_pos hz)).comp z
        (mdifferentiableAt_iff_differentiableAt.2 (differentiableAt_pow _))
    have hd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) s (g z) := by
      change MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) s (D.e (z ^ L.degree))
      rw [← F.project_terminal hz]
      exact hsd.self_of_nhds
    refine (hd.comp z hg).congr_of_eventuallyEq ?_
    filter_upwards [(F.continuousOn_terminal.continuousAt hzn).eventually hsp, hzn] with w hw hwR
    exact hw.symm.trans (congrArg s (F.project_terminal hwR))

/-- The annulus modulus is divided by the actual covering degree. -/
theorem mod_annulus (F : D.RadialLift L) (cov : IsCoveringMap p)
    (hpd : ∀ y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) p y) :
    (F.annulus cov hpd).mod = ENNReal.ofReal ((Real.log (D.r₂ / D.r₁) / (2 * Real.pi)) / L.degree) := by
  rw [ConfAnnulus.mod_eq]
  change ENNReal.ofReal (Real.log (rootRadius D.r₂ L.degree / rootRadius D.r₁ L.degree) /
    (2 * Real.pi)) = _
  congr 1
  rw [Real.log_div (rootRadius_pos D.r₂ (D.pos.trans D.lt) _).ne'
    (rootRadius_pos D.r₁ D.pos _).ne', Real.log_div (D.pos.trans D.lt).ne' D.pos.ne']
  simp only [rootRadius, Real.log_rpow D.pos, Real.log_rpow (D.pos.trans D.lt)]
  ring

/-- A radial path based at the core radius is constant in the downstairs annulus. -/
theorem radialAt_eq_of_norm_eq (t : I) {z : ℂ} (hz : ‖z‖ = D.coreRadius) : D.radialAt t z = z := by
  have hz0 : z ≠ 0 := norm_pos_iff.1 (hz ▸ D.pos.trans D.coreRadius_mem.1)
  rw [radialAt_eq D t hz0, hz, show (1 - (t : ℝ)) * D.coreRadius + (t : ℝ) * D.coreRadius =
    D.coreRadius by ring]
  have h := D.radialAt_one hz0
  rw [radialAt_eq D 1 hz0, hz] at h
  simpa only [Icc.coe_one, sub_self, zero_mul, one_mul, zero_add] using h

/-- The terminal annulus has the original specified lifted core class. -/
theorem annulus_core_homotopic (F : D.RadialLift L) (cov : IsCoveringMap p)
    (hpd : ∀ y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) p y) :
    (F.annulus cov hpd).core.Homotopic L.loop := by
  let E := F.annulus cov hpd
  let r := rootRadius D.coreRadius L.degree
  have hr : E.r₁ < r ∧ r < E.r₂ :=
    ⟨rootRadius_lt D.pos D.coreRadius_mem.1 L.degree_pos,
      rootRadius_lt (D.pos.trans D.coreRadius_mem.1) D.coreRadius_mem.2 L.degree_pos⟩
  have hr0 : 0 < r := rootRadius_pos _ (D.pos.trans D.coreRadius_mem.1) _
  have hloop : E.radialLoop r hr = L.loop := by
    apply ContinuousMap.ext
    intro z
    let w : D.rootDomain L.degree := ⟨(r : ℂ) * z, E.mem_dom_of_norm hr z⟩
    have hρ : ‖((w : ℂ) ^ L.degree)‖ = D.coreRadius := by
      rw [norm_pow, show (w : ℂ) = (r : ℂ) * z from rfl, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hr0.le, Circle.norm_coe, mul_one]
      exact rootRadius_pow D.coreRadius (D.pos.trans D.coreRadius_mem.1) L.degree_pos
    have hproj (t : I) : p (F.F (t, w)) = p (F.F (0, w)) := by
      rw [F.projection, F.projection, radialAt_eq_of_norm_eq (D := D) t hρ, radialAt_eq_of_norm_eq (D := D) 0 hρ]
    have h := cov.eq_of_comp_eq (show Continuous (fun t : I => F.F (t, w)) by fun_prop)
      (show Continuous (fun _ : I => F.F (0, w)) by fun_prop)
      (funext fun t => hproj t) 0 rfl
    change F.terminal ((r : ℂ) * z) = L.loop z
    rw [F.terminal_eq w.2, show F.F (1, w) = F.F (0, w) from congrFun h 1, F.start]
    exact congrArg L.loop (discAngle_scale r hr0 z)
  rw [← hloop]
  exact E.radialLoop_homotopic E.coreRadius_mem hr

/-- Lifts with disjoint core images have disjoint open annulus images. -/
theorem disjoint_annulusImage (F : D.RadialLift L) (H : D.RadialLift M)
    (cov : IsCoveringMap p) (hpd : ∀ y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) p y)
    (h : Disjoint (range L.loop) (range M.loop)) :
    Disjoint (F.annulus cov hpd).image (H.annulus cov hpd).image := by
  rw [Set.disjoint_left]
  rintro y ⟨z, hz, rfl⟩ ⟨w, hw, hzw⟩
  change H.terminal w = F.terminal z at hzw
  rw [H.terminal_eq hw, F.terminal_eq hz] at hzw
  have heq := F.core_eq_of_end_eq H cov hzw.symm
  exact Set.disjoint_left.1 h (mem_range_self _) ⟨_, heq.symm⟩

end Thurston.ConfAnnulus.RadialLift
