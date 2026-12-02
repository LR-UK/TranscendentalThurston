module

public import Thurston.Topology.AnnulusCircles
public import Thurston.Topology.AnnularProjection
public import Thurston.Topology.HomotopicLift

@[expose] public section

/-! # An embedded annulus in the class of `γ`, lifted to the round annular cover (route A, M2)

Fix a loop `γ` in `X ∖ A` with a periodic lift whose deck element `G` is a dilation `N ∘ G = kN`
(`ℓ = |log k|`). Let `e` be injective and holomorphic on `r₁ < |z| < r₂`, avoiding `A`, whose circle
`θ ↦ e(ρθ)` is freely homotopic to `γ`.

* `exists_planar_lift`: `e` has a strip lift with deck element `G` (`exists_periodic_lift_of_homotopic`
  and `exists_strip_lift`).
* `annProj_annulusMap`: `annProj ∘ annulusMap = e` on the annulus.
* `exists_circle_data`: each circle `|z| = r` gives a simple loop `θ ↦ e(rθ)` in `X ∖ A`, a lift with
  deck element `G`, and its planar loop `θ ↦ annulusMap(rθ)` in `dilAnnulus ℓ`. These are the
  hypotheses of the band injectivity theorem `hqMap_eq_of_pi_eq`.
-/

open Set Metric Complex Topology TauCeti
open scoped Manifold

noncomputable section

namespace Thurston.MS.IsHoloDiscCover

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {A : Set X} {π : ℂ → X}

/-- **A strip lift of an annulus in the class of `γ`, with the deck element of `γ`.** -/
theorem exists_planar_lift (hπ : IsHoloDiscCover A π) (γ : C(Circle, (Aᶜ : Set X)))
    {Γγ : C(ℝ, ball (0 : ℂ) 1)} (hΓγ : ∀ s, π (Γγ s) = γ (Circle.exp (2 * Real.pi * s)))
    {G : ℂ → ℂ} (hG : IsDiskAutPlus G) (hGπ : ∀ z : ℂ, ‖z‖ < 1 → π (G z) = π z)
    (hGΓγ : ∀ s, (Γγ (s + 1) : ℂ) = G (Γγ s)) {e : ℂ → X} {r₁ r₂ ρ : ℝ} (h0 : 0 < r₁)
    (h12 : r₁ < r₂) (hρ : r₁ < ρ ∧ ρ < r₂) (he : ContinuousOn e (LiZhongQC.annulus r₁ r₂))
    (heA : ∀ z ∈ LiZhongQC.annulus r₁ r₂, e z ∉ A) (δ : C(Circle, (Aᶜ : Set X)))
    (hδ : ∀ θ : Circle, (δ θ : X) = e (ρ * θ)) (hγδ : γ.Homotopic δ) :
    ∃ E : ℂ → ℂ, ContinuousOn E (logStrip r₁ r₂) ∧
      (∀ w ∈ logStrip r₁ r₂, ‖E w‖ < 1 ∧ π (E w) = e (exp w)) ∧
      ∀ w ∈ logStrip r₁ r₂, E (w + 2 * Real.pi * I) = G (E w) := by
  obtain ⟨Γδ, hΓδ, hGΓδ⟩ := hπ.exists_periodic_lift_of_homotopic γ δ hγδ Γγ hΓγ hG hGπ hGΓγ
  have hΓc : ∀ s : ℝ, π (Γδ s) = e (ρ * exp (2 * Real.pi * s * I)) := fun s => by
    rw [hΓδ, hδ, Circle.coe_exp]; push_cast; ring_nf
  obtain ⟨E, hEc, hE, -, hEG⟩ := exists_strip_lift hπ h0 h12 hρ he heA hΓc hG hGπ hGΓδ
  exact ⟨E, hEc, hE, hEG⟩

/-- **The projection of the planar annulus is the original annulus.** -/
theorem annProj_annulusMap {G : ℂ → ℂ} (hGd : ∀ z : ℂ, ‖z‖ < 1 → ‖G z‖ < 1)
    (hGπ : ∀ z : ℂ, ‖z‖ < 1 → π (G z) = π z) {ζ : ℂ} {x k : ℝ} (hζ : ‖ζ‖ = 1) (hk : 0 < k)
    (hk1 : k ≠ 1) (hkM : ∀ z : ℂ, ‖z‖ < 1 → cayleyAt ζ (G z) - x = k * (cayleyAt ζ z - x))
    {e : ℂ → X} {r₁ r₂ : ℝ} (h0 : 0 < r₁) {E : ℂ → ℂ}
    (hE : ∀ w ∈ logStrip r₁ r₂, ‖E w‖ < 1 ∧ π (E w) = e (exp w)) {z : ℂ}
    (hz : z ∈ LiZhongQC.annulus r₁ r₂) :
    annProj π ζ x |Real.log k| (annulusMap ζ x |Real.log k| E z) = e z := by
  have hw := log_mem_logStrip hz h0
  have hz0 : z ≠ 0 := fun h => by
    have := hz.1; rw [h, norm_zero] at this; linarith
  show annProj π ζ x |Real.log k| (hqMap |Real.log k| (cayleyAt ζ (E (log z)) - x)) = e z
  rw [annProj_hqMap hGd hGπ hζ hk hk1 hkM (cayleyAt_sub_im_pos hζ (hE _ hw).1 x),
    cayleyInv_cayleyAt hζ (hE _ hw).1, (hE _ hw).2, exp_log hz0]

/-- **The data of a circle of a lifted annulus.** -/
theorem exists_circle_data (hπ : IsHoloDiscCover A π) {e : ℂ → X} {r₁ r₂ : ℝ}
    (h0 : 0 < r₁) (h12 : r₁ < r₂) (heinj : InjOn e (LiZhongQC.annulus r₁ r₂))
    (heh : ∀ z ∈ LiZhongQC.annulus r₁ r₂, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e z)
    (heA : ∀ z ∈ LiZhongQC.annulus r₁ r₂, e z ∉ A)
    {E G : ℂ → ℂ} (hEc : ContinuousOn E (logStrip r₁ r₂))
    (hE : ∀ w ∈ logStrip r₁ r₂, ‖E w‖ < 1 ∧ π (E w) = e (exp w))
    (hEG : ∀ w ∈ logStrip r₁ r₂, E (w + 2 * Real.pi * I) = G (E w)) {ζ : ℂ} {x k : ℝ}
    (hζ : ‖ζ‖ = 1) (hk : 0 < k) (hk1 : k ≠ 1)
    (hkM : ∀ z : ℂ, ‖z‖ < 1 → cayleyAt ζ (G z) - x = k * (cayleyAt ζ z - x))
    {r : ℝ} (hr : r₁ < r ∧ r < r₂) :
    ∃ (γc : C(Circle, (Aᶜ : Set X))) (Γc : C(ℝ, ball (0 : ℂ) 1)) (αc : C(Circle, ℂ)),
      (∀ θ : Circle, (γc θ : X) = e (r * θ)) ∧ IsSimpleLoop γc ∧
      (∀ s, π (Γc s) = γc (Circle.exp (2 * Real.pi * s))) ∧
      (∀ s, (Γc (s + 1) : ℂ) = G (Γc s)) ∧
      (∀ s : ℝ, αc (Circle.exp (2 * Real.pi * s)) =
        hqMap |Real.log k| (cayleyAt ζ (Γc s) - x)) ∧
      range αc = annulusMap ζ x |Real.log k| E '' sphere 0 r ∧
      (∀ θ, αc θ ∈ dilAnnulus |Real.log k|) := by
  have hr0 : 0 < r := h0.trans hr.1
  have hsph : sphere (0 : ℂ) r ⊆ LiZhongQC.annulus r₁ r₂ := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz; exact ⟨hz ▸ hr.1, hz ▸ hr.2⟩
  have hm : ∀ θ : Circle, (r : ℂ) * θ ∈ LiZhongQC.annulus r₁ r₂ := fun θ => hsph (by
    rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
      Circle.norm_coe, mul_one])
  have hEd : ∀ w ∈ logStrip r₁ r₂, ‖E w‖ < 1 := fun w hw => (hE w hw).1
  have hdiff := fun z (hz : z ∈ LiZhongQC.annulus r₁ r₂) =>
    differentiableAt_annulusMap hπ h0 h12 heh hEc hE hEG hζ hk hk1 hkM hz
  have hcont : ContinuousOn (annulusMap ζ x |Real.log k| E) (sphere 0 r) := fun z hz =>
    (hdiff z (hsph hz)).continuousAt.continuousWithinAt
  obtain ⟨α, hαr, hα⟩ := exists_circle_loop hr0 hcont
  have hec : ContinuousOn e (LiZhongQC.annulus r₁ r₂) := fun z hz =>
    (heh z hz).continuousAt.continuousWithinAt
  let γc : C(Circle, (Aᶜ : Set X)) :=
    ⟨fun θ => ⟨e (r * θ), heA _ (hm θ)⟩,
      (hec.comp_continuous (continuous_const.mul continuous_subtype_val) hm).subtype_mk _⟩
  have hline : ∀ s : ℝ, (Real.log r : ℂ) + 2 * Real.pi * s * I ∈ logStrip r₁ r₂ := fun s => by
    have hre : ((Real.log r : ℂ) + 2 * Real.pi * s * I).re = Real.log r := by simp
    show Real.log r₁ < _ ∧ _ < Real.log r₂
    rw [hre]; exact ⟨Real.log_lt_log h0 hr.1, Real.log_lt_log hr0 hr.2⟩
  let Γr : C(ℝ, ball (0 : ℂ) 1) :=
    ⟨fun s => ⟨E (Real.log r + 2 * Real.pi * s * I), mem_ball_zero_iff.2 (hEd _ (hline s))⟩,
      (hEc.comp_continuous (by fun_prop) hline).subtype_mk _⟩
  have hexp : ∀ s : ℝ, exp ((Real.log r : ℂ) + 2 * Real.pi * s * I) =
      (r : ℂ) * (Circle.exp (2 * Real.pi * s) : ℂ) := fun s => by
    rw [Circle.coe_exp, exp_add, ← ofReal_exp, Real.exp_log hr0]; push_cast; ring_nf
  refine ⟨γc, Γr, α, fun θ => rfl, ?_, ?_, ?_, ?_, hαr, ?_⟩
  · intro θ θ' h
    have h' : e (r * θ) = e (r * θ') := congrArg Subtype.val h
    have := heinj (hm θ) (hm θ') h'
    exact Subtype.ext (mul_left_cancel₀ (by exact_mod_cast hr0.ne') this)
  · intro s
    show π (E _) = e _
    rw [(hE _ (hline s)).2, hexp]
  · intro s
    show E _ = G (E _)
    rw [← hEG _ (hline s)]; congr 1; push_cast; ring
  · intro s
    rw [hα]
    show annulusMap ζ x |Real.log k| E _ = stripMap ζ x |Real.log k| E _
    have hz := hm (Circle.exp (2 * Real.pi * s))
    have hz0 : (r : ℂ) * (Circle.exp (2 * Real.pi * s) : ℂ) ≠ 0 := fun h => by
      have := hz.1; rw [h, norm_zero] at this; linarith
    refine stripMap_eq_of_exp_eq hEd hEG hζ hk hk1 hkM (log_mem_logStrip hz h0) (hline s) ?_
    rw [exp_log hz0, hexp]
  · intro θ
    rw [hα]
    exact annulusMap_mem h0 hEd hζ hk hk1 (hm θ)

end Thurston.MS.IsHoloDiscCover
