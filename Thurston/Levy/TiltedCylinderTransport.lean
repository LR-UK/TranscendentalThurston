module

public import Thurston.Levy.TiltedCylinderTeichStretch

@[expose] public section

/-! # Transport of a full embedded flat cylinder along the ray -/

open Set Complex Function LiZhongQC Filter Topology
open scoped ENNReal ContDiff Manifold
noncomputable section
namespace Thurston

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y]

/-- The actual image of an embedded cylinder is a flat cylinder for
a rotation and scaling of the terminal differential. Its modulus
is the area divided by the squared length of the stretched core. -/
theorem FlatCylChart.exists_teichStretch_image
    {T : X ≃ₜ Y} {q : X → ℂ → ℂ} {q' : Y → ℂ → ℂ} {k t : ℝ}
    (hT : IsTeichmullerMap T q q' k)
    (hK : (1 + k) / (1 - k) = Real.exp (2 * t))
    {v c : ℂ} (hcv : v * c ^ 2 = -1) (D : FlatCylChart (v • q)) :
    let C := (Real.exp t : ℂ) * unstretch t c
    ∃ E : FlatCylChart ((-1 / C ^ 2) • q'),
      E.annulus.image = T '' D.annulus.image ∧
      E.annulus.mod = ENNReal.ofReal (tiltedMod (Complex.normSq c * (D.w * D.ℓ))
        (D.ℓ * c.re) (D.ℓ * c.im) t) := by
  intro C
  have hv : v ≠ 0 := by
    intro hz
    simp [hz] at hcv
  have hc : c ≠ 0 := by
    intro hz
    simp [hz] at hcv
  let e := straightenStretchedStripHomeomorph t hc
  let w := stretchedStripHeightFactor t c * D.w
  have hF : ∀ z ∈ flatStrip D.w, ContinuousAt D.F z ∧
      AnalyticAt ℂ (fun u => chartAt ℂ (D.F z) (D.F u)) z ∧
      ∀ᶠ u in 𝓝 z, q (D.F z) (chartAt ℂ (D.F z) (D.F u)) *
        deriv (fun u => chartAt ℂ (D.F z) (D.F u)) u ^ 2 = c ^ 2 := by
    intro z hz
    obtain ⟨hcont, hanalytic, hcoeff⟩ := D.vert z hz
    refine ⟨hcont, hanalytic, ?_⟩
    filter_upwards [hcoeff] with u hu
    change (v * q (D.F z) (chartAt ℂ (D.F z) (D.F u))) *
      deriv (fun u => chartAt ℂ (D.F z) (D.F u)) u ^ 2 = -1 at hu
    apply mul_left_cancel₀ hv
    rwa [← mul_assoc, hcv]
  have hStrip : e '' flatStrip D.w = flatStrip w :=
    straightenStretchedStrip_image_flatStrip t hc D.w
  have hmem (z : ℂ) (hz : z ∈ flatStrip w) : e.symm z ∈ flatStrip D.w := by
    obtain ⟨p, hp, hpz⟩ := hStrip.symm ▸ hz
    exact (e.eq_symm_apply.2 hpz).subst hp
  have hTrans (z : ℂ) (a : ℝ) : e (z + a) = e z + a :=
    straightenStretchedStrip_add_real hc z a
  have hTransInv (z : ℂ) (a : ℝ) : e.symm (z + a) = e.symm z + a := by
    apply e.injective
    rw [e.apply_symm_apply, hTrans, e.apply_symm_apply]
  have hper (z : ℂ) (hz : z ∈ flatStrip w) :
      (T ∘ D.F ∘ e.symm) (z + D.ℓ) = (T ∘ D.F ∘ e.symm) z := by
    simp only [Function.comp_apply, hTransInv, D.per _ (hmem z hz)]
  have hinj (z : ℂ) (hz : z ∈ flatStrip w) (u : ℂ) (hu : u ∈ flatStrip w)
      (he : (T ∘ D.F ∘ e.symm) z = (T ∘ D.F ∘ e.symm) u) :
      ∃ n : ℤ, u = z + n * D.ℓ := by
    obtain ⟨n, hn⟩ := D.inj _ (hmem z hz) _ (hmem u hu) (T.injective he)
    refine ⟨n, ?_⟩
    have h := congrArg e hn
    rw [← Complex.ofReal_intCast, ← Complex.ofReal_mul] at h
    rwa [hTrans, e.apply_symm_apply, e.apply_symm_apply, Complex.ofReal_mul, Complex.ofReal_intCast] at h
  let E : FlatCylChart ((-1 / C ^ 2) • q') :=
    ⟨T ∘ D.F ∘ e.symm, w, D.ℓ, mul_pos (stretchedStripHeightFactor_pos hc) D.hw, D.hℓ,
      hper, hinj, isVerticalCylinderChart_straightened_teichStretch hT hK hc hF⟩
  refine ⟨E, ?_, ?_⟩
  · rw [E.image_annulus, D.image_annulus, ← hStrip]
    simp only [E, image_image, Function.comp_apply, e.symm_apply_apply]
  · rw [E.mod_annulus]
    exact congrArg ENNReal.ofReal (stretchedStrip_modulus_eq_tiltedMod t hc D.hℓ)

end Thurston
