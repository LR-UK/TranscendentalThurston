module

public import Thurston.Topology.AnnulusPowerLift

@[expose] public section

/-! # Lifting the radial contraction and keeping track of the core image -/

open Set Function Filter Complex Topology LiZhongQC
open scoped Manifold ContDiff unitInterval ENNReal

noncomputable section

namespace Thurston

variable {Y X : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
  [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  {p : Y → X}

namespace ConfAnnulus

variable (D : ConfAnnulus X)

/-- The source round domain of a finite annular lift. -/
def rootDomain (d : ℕ) : Set ℂ := annulus (rootRadius D.r₁ d) (rootRadius D.r₂ d)

theorem isOpen_rootDomain (d : ℕ) : IsOpen (D.rootDomain d) := isOpen_annulus _ _

theorem rootDomain_ne_zero {d : ℕ} (z : D.rootDomain d) : (z : ℂ) ≠ 0 :=
  norm_pos_iff.1 ((rootRadius_pos D.r₁ D.pos d).trans z.2.1)

/-- A family of lifted radial paths from the given closed core. -/
structure RadialLift (L : ClosedCircleLift p D.core) where
  F : C(I × D.rootDomain L.degree, Y)
  projection : ∀ t z, p (F (t, z)) = D.e (D.radialAt t ((z : ℂ) ^ L.degree))
  start : ∀ z, F (0, z) = L.loop (discAngle z (D.rootDomain_ne_zero z))

/-- Lift all radial paths from the closed core simultaneously. -/
def radialLift (cov : IsCoveringMap p) (L : ClosedCircleLift p D.core) : D.RadialLift L := by
  let R := D.rootDomain L.degree
  let a : C(R, Circle) :=
    ⟨fun z => discAngle z (D.rootDomain_ne_zero z),
      ((continuous_subtype_val : Continuous (Subtype.val : R → ℂ)).div
        (Complex.continuous_ofReal.comp continuous_subtype_val.norm) (fun z => by
          change (‖(z : ℂ)‖ : ℂ) ≠ 0
          exact_mod_cast norm_ne_zero_iff.2 (D.rootDomain_ne_zero z))).subtype_mk _⟩
  let P : C(R, D.dom) := ⟨fun z => ⟨(z : ℂ) ^ L.degree, D.pow_mem_dom L.degree_pos z.2⟩,
    (continuous_subtype_val.pow L.degree).subtype_mk _⟩
  let c : C(I × R, I × D.dom) := ⟨fun q => (q.1, P q.2),
    continuous_fst.prodMk (P.continuous.comp continuous_snd)⟩
  let K : C(I × R, X) := ⟨fun q => D.e (D.radialAt q.1 ((q.2 : ℂ) ^ L.degree)),
    D.continuousOn_e.comp_continuous (D.continuous_radialAt.comp c.continuous)
      (fun q => D.radialAt_mem q.1 (P q.2).2)⟩
  let f₀ := L.loop.comp a
  have hK₀ (z : R) : K (0, z) = p (f₀ z) := by
    change D.e (D.radialAt 0 ((z : ℂ) ^ L.degree)) = p (L.loop (a z))
    rw [L.projection, radialAt_eq D _ (pow_ne_zero _ (D.rootDomain_ne_zero z)),
      discAngle_pow (z : ℂ) (D.rootDomain_ne_zero z) L.degree]
    simp only [Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
    rfl
  let F := cov.liftHomotopy K f₀ hK₀
  exact ⟨F, fun t z => congrFun (cov.liftHomotopy_lifts K f₀ hK₀) (t, z),
    fun z => cov.liftHomotopy_zero K f₀ hK₀ z⟩

namespace RadialLift

variable {D} {L M : ClosedCircleLift p D.core} (F : D.RadialLift L) (H : D.RadialLift M)

/-- At the endpoint the lift projects by the degree power map. -/
theorem project_end (z : D.rootDomain L.degree) :
    p (F.F (1, z)) = D.e ((z : ℂ) ^ L.degree) := by
  rw [F.projection, D.radialAt_one (pow_ne_zero _ (D.rootDomain_ne_zero z))]

/-- Radial paths over the same endpoint have the same lifts if their end points
agree. In particular their specified points on the lifted cores agree. -/
theorem core_eq_of_end_eq (cov : IsCoveringMap p)
    {z : D.rootDomain L.degree} {w : D.rootDomain M.degree}
    (h : F.F (1, z) = H.F (1, w)) :
    L.loop (discAngle z (D.rootDomain_ne_zero z)) =
      M.loop (discAngle w (D.rootDomain_ne_zero w)) := by
  have hp : (z : ℂ) ^ L.degree = (w : ℂ) ^ M.degree :=
    D.inj (D.pow_mem_dom L.degree_pos z.2) (D.pow_mem_dom M.degree_pos w.2)
      ((F.project_end z).symm.trans ((congrArg p h).trans (H.project_end w)))
  have he := cov.eq_of_comp_eq (show Continuous (fun t : I => F.F (t, z)) by fun_prop)
    (show Continuous (fun t : I => H.F (t, w)) by fun_prop)
    (funext fun t => by change p (F.F (t, z)) = p (H.F (t, w)); rw [F.projection, H.projection, hp])
    1 h
  rw [← F.start z, ← H.start w]
  exact congrFun he 0

/-- The endpoint annulus map is injective because the specified core lift is simple. -/
theorem injective_end (cov : IsCoveringMap p) :
    Injective (fun z : D.rootDomain L.degree => F.F (1, z)) := by
  intro z w he
  have hAng := L.simple (F.core_eq_of_end_eq F cov he)
  have hPow : (z : ℂ) ^ L.degree = (w : ℂ) ^ L.degree :=
    D.inj (D.pow_mem_dom L.degree_pos z.2) (D.pow_mem_dom L.degree_pos w.2)
      ((F.project_end z).symm.trans ((congrArg p he).trans (F.project_end w)))
  have hn : ‖(z : ℂ)‖ = ‖(w : ℂ)‖ := by
    apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) L.degree_pos.ne').1
    simpa only [norm_pow] using congrArg norm hPow
  apply Subtype.ext
  have h := congrArg (fun x : Circle => (x : ℂ)) hAng
  simp only [coe_discAngle] at h
  rw [hn] at h
  exact (div_left_inj₀ (by exact_mod_cast norm_ne_zero_iff.2 (D.rootDomain_ne_zero w))).1 h

end RadialLift

end ConfAnnulus

end Thurston
