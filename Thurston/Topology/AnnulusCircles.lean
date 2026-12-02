module

public import Thurston.Topology.AnnulusDescent
public import Thurston.Topology.AnnulusSides

@[expose] public section

/-! # Circles of a lifted annulus are Jordan curves around the hole (band route A, P1)

* `exists_circle_loop`: the restriction of a map continuous on the circle `|z| = r` is a loop on
  `Circle` with image `f '' sphere 0 r`.
* `annulusMap_circle_jordan`: for the annulus map of a strip lift (`AnnulusDescent`), the image of
  every circle `|z| = r` (`r₁ < r < r₂`) is a Jordan curve with `0` in its filled hull. Its lift
  `s ↦ E(log r + 2πis)` is periodic with the dilation deck element, so the winding lemma
  `zero_mem_filledHull_annulus_loop` applies.
-/

open Set Metric Complex Topology Filter TauCeti
open scoped Manifold

noncomputable section

namespace Thurston

/-- The loop `θ ↦ f(rθ)`. -/
theorem exists_circle_loop {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : ContinuousOn f (sphere 0 r)) :
    ∃ α : C(Circle, ℂ), range α = f '' sphere 0 r ∧ ∀ θ : Circle, α θ = f (r * θ) := by
  have hmem : ∀ θ : Circle, (r : ℂ) * θ ∈ sphere (0 : ℂ) r := fun θ => by
    rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
      Circle.norm_coe, mul_one]
  refine ⟨⟨fun θ => f (r * θ), hf.comp_continuous (by fun_prop) hmem⟩, ?_, fun θ => rfl⟩
  ext w
  constructor
  · rintro ⟨θ, rfl⟩; exact ⟨_, hmem θ, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hz
    have hz0 : z ≠ 0 := fun h => by rw [h, norm_zero] at hz; linarith
    have hn : ‖(z / r : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, hz, div_self hr.ne']
    refine ⟨⟨z / r, by simpa [Submonoid.unitSphere, mem_sphere_zero_iff_norm] using hn⟩, ?_⟩
    show f (r * (z / r)) = f z
    rw [mul_div_cancel₀ _ (by exact_mod_cast hr.ne')]

namespace MS.IsHoloDiscCover

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {A : Set X} {π : ℂ → X}

/-- **Circles of a lifted annulus are Jordan curves around `0`.** -/
theorem annulusMap_circle_jordan (hπ : IsHoloDiscCover A π) {e : ℂ → X} {r₁ r₂ : ℝ}
    (h0 : 0 < r₁) (h12 : r₁ < r₂) (heinj : InjOn e (LiZhongQC.annulus r₁ r₂))
    (heh : ∀ z ∈ LiZhongQC.annulus r₁ r₂, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e z)
    {E G : ℂ → ℂ} (hEc : ContinuousOn E (logStrip r₁ r₂))
    (hE : ∀ w ∈ logStrip r₁ r₂, ‖E w‖ < 1 ∧ π (E w) = e (exp w))
    (hEG : ∀ w ∈ logStrip r₁ r₂, E (w + 2 * Real.pi * I) = G (E w)) {ζ : ℂ} {x k : ℝ}
    (hζ : ‖ζ‖ = 1) (hk : 0 < k) (hk1 : k ≠ 1)
    (hkM : ∀ z : ℂ, ‖z‖ < 1 → cayleyAt ζ (G z) - x = k * (cayleyAt ζ z - x))
    {r : ℝ} (hr : r₁ < r ∧ r < r₂) :
    IsJordanCurve (annulusMap ζ x |Real.log k| E '' sphere 0 r) ∧
      (0 : ℂ) ∈ filledHull (annulusMap ζ x |Real.log k| E '' sphere 0 r) := by
  have hr0 : 0 < r := h0.trans hr.1
  have hsph : sphere (0 : ℂ) r ⊆ LiZhongQC.annulus r₁ r₂ := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz; exact ⟨hz ▸ hr.1, hz ▸ hr.2⟩
  have hEd : ∀ w ∈ logStrip r₁ r₂, ‖E w‖ < 1 := fun w hw => (hE w hw).1
  have hdiff := fun z (hz : z ∈ LiZhongQC.annulus r₁ r₂) =>
    differentiableAt_annulusMap hπ h0 h12 heh hEc hE hEG hζ hk hk1 hkM hz
  have hcont : ContinuousOn (annulusMap ζ x |Real.log k| E) (sphere 0 r) := fun z hz =>
    (hdiff z (hsph hz)).continuousAt.continuousWithinAt
  have hinj := injOn_annulusMap hπ h0 h12 heinj hE hEG hζ hk hk1 hkM
  obtain ⟨α, hαr, hα⟩ := exists_circle_loop hr0 hcont
  have hαinj : Function.Injective α := fun θ θ' h => by
    rw [hα, hα] at h
    have hm : ∀ θ : Circle, (r : ℂ) * θ ∈ LiZhongQC.annulus r₁ r₂ := fun θ => hsph (by
      rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
        Circle.norm_coe, mul_one])
    have := hinj (hm θ) (hm θ') h
    exact Subtype.ext (mul_left_cancel₀ (by exact_mod_cast hr0.ne') this)
  refine ⟨hαr ▸ isJordanCurve_range α.continuous hαinj, ?_⟩
  -- the lift of the circle
  have hline : ∀ s : ℝ, (Real.log r : ℂ) + 2 * Real.pi * s * I ∈ logStrip r₁ r₂ := fun s => by
    have hre : ((Real.log r : ℂ) + 2 * Real.pi * s * I).re = Real.log r := by simp
    show Real.log r₁ < _ ∧ _ < Real.log r₂
    rw [hre]; exact ⟨Real.log_lt_log h0 hr.1, Real.log_lt_log hr0 hr.2⟩
  let Γr : C(ℝ, ball (0 : ℂ) 1) :=
    ⟨fun s => ⟨E (Real.log r + 2 * Real.pi * s * I), mem_ball_zero_iff.2 (hEd _ (hline s))⟩,
      (hEc.comp_continuous (by fun_prop) hline).subtype_mk _⟩
  have hGΓr : ∀ s, (Γr (s + 1) : ℂ) = G (Γr s) := fun s => by
    show E _ = G (E _)
    rw [← hEG _ (hline s)]; congr 1; push_cast; ring
  have hαΓ : ∀ s : ℝ, α (Circle.exp (2 * Real.pi * s)) =
      hqMap |Real.log k| (cayleyAt ζ (Γr s) - x) := fun s => by
    rw [hα]
    show annulusMap ζ x |Real.log k| E _ = stripMap ζ x |Real.log k| E _
    have hz : (r : ℂ) * (Circle.exp (2 * Real.pi * s) : ℂ) ∈ LiZhongQC.annulus r₁ r₂ := hsph (by
      rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
        Circle.norm_coe, mul_one])
    have hz0 : (r : ℂ) * (Circle.exp (2 * Real.pi * s) : ℂ) ≠ 0 := fun h => by
      have := hz.1; rw [h, norm_zero] at this; linarith
    refine stripMap_eq_of_exp_eq hEd hEG hζ hk hk1 hkM (log_mem_logStrip hz h0) (hline s) ?_
    rw [exp_log hz0, Circle.coe_exp, exp_add, ← ofReal_exp, Real.exp_log hr0]
    push_cast; ring_nf
  have := MS.IsHoloDiscCover.zero_mem_filledHull_annulus_loop Γr hGΓr hζ hk hk1 hkM α hαΓ
  rwa [hαr] at this

end MS.IsHoloDiscCover

end Thurston
