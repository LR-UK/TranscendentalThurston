module

public import Thurston.Levy.RoundAnnulusStrip
public import Thurston.Cylinder.CylinderLift

@[expose] public section

/-! # Flat charts of cylindrical annuli on a Riemann surface -/

open Set Complex Filter Topology
open scoped Manifold ContDiff ENNReal Real
noncomputable section

namespace Thurston

/-- An embedded annulus with coefficient `c / z^2` is a vertical
flat-cylinder chart after multiplying the differential by the unit
scalar `‖c‖ / c`. The chart retains the full annulus and its modulus. -/
theorem ConfAnnulus.exists_flatCylChart_of_pullback_eq
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] {q : Y → ℂ → ℂ}
    (E : ConfAnnulus Y) {c : ℂ} (hc : c ≠ 0)
    (hcoeff : ∀ z ∈ E.dom, ∀ p : Y, E.e z ∈ (chartAt ℂ p).source →
      q p (chartAt ℂ p (E.e z)) * deriv (chartAt ℂ p ∘ E.e) z ^ 2 = c / z ^ 2) :
    ∃ D : FlatCylChart (fun p z => (‖c‖ : ℂ) / c * q p z),
      D.annulus.image = E.image ∧ D.annulus.mod = E.mod := by
  let s := Real.sqrt ‖c‖
  have hs : 0 < s := Real.sqrt_pos.2 (norm_pos_iff.2 hc)
  have hsq : (s : ℂ) ^ 2 = (‖c‖ : ℂ) := by
    exact_mod_cast (Real.sq_sqrt (norm_nonneg c))
  let w := s * Real.log (E.r₂ / E.r₁)
  let ℓ := 2 * π * s
  have hw : 0 < w := mul_pos hs (Real.log_pos ((one_lt_div E.pos).2 E.lt))
  have hℓ : 0 < ℓ := mul_pos (mul_pos (by norm_num) Real.pi_pos) hs
  obtain ⟨g, hg, hgd, hgp, hgi⟩ := exists_roundAnnulus_flatStrip_parameter E.pos E.lt hs
  change g '' flatStrip w = E.dom at hg
  have hmaps : MapsTo g (flatStrip w) E.dom := fun z hz => hg ▸ mem_image_of_mem _ hz
  let F := E.e ∘ g
  have hper : ∀ z ∈ flatStrip w, F (z + ℓ) = F z := fun z _ => congrArg E.e (hgp z)
  have hinj : ∀ z ∈ flatStrip w, ∀ z' ∈ flatStrip w, F z = F z' →
      ∃ n : ℤ, z' = z + n * ℓ := fun z hz z' hz' he =>
    hgi z z' (E.inj (hmaps hz) (hmaps hz') he)
  have hvert : IsVerticalCylinderChart (fun p z => (‖c‖ : ℂ) / c * q p z) F w := by
    intro v hv
    have hvF : ContinuousAt F v :=
      (E.holo _ (hmaps hv)).continuousAt.comp (hgd v).continuousAt
    let p := F v
    have hsource : ∀ᶠ z in 𝓝 v, F z ∈ (chartAt ℂ p).source :=
      hvF.eventually ((chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p))
    have hstrip : ∀ᶠ z in 𝓝 v, z ∈ flatStrip w := (isOpen_flatStrip w).mem_nhds hv
    have hdE : ∀ z ∈ flatStrip w, F z ∈ (chartAt ℂ p).source →
        DifferentiableAt ℂ (chartAt ℂ p ∘ E.e) (g z) := by
      intro z hz hp
      exact mdifferentiableAt_iff_differentiableAt.1
        ((mdifferentiableAt_atlas (chart_mem_atlas ℂ p)
          (show E.e (g z) ∈ (chartAt ℂ p).source from hp)).comp (g z) (E.holo _ (hmaps hz)))
    have hd : ∀ᶠ z in 𝓝 v, DifferentiableAt ℂ (chartAt ℂ p ∘ F) z := by
      filter_upwards [hstrip, hsource] with z hz hp
      exact (hdE z hz hp).comp z (hgd z).differentiableAt
    refine ⟨hvF, analyticAt_iff_eventually_differentiableAt.2 hd, ?_⟩
    filter_upwards [hstrip, hsource] with z hz hp
    have hs₀ : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    have hg₀ : g z ≠ 0 := norm_pos_iff.1 (E.pos.trans (hmaps hz).1)
    have hchain : deriv (chartAt ℂ p ∘ F) z =
        deriv (chartAt ℂ p ∘ E.e) (g z) * ((-Complex.I / s) * g z) := by
      exact (((hdE z hz hp).hasDerivAt).comp z (hgd z)).deriv
    change (‖c‖ : ℂ) / c * q p (chartAt ℂ p (F z)) *
      deriv (chartAt ℂ p ∘ F) z ^ 2 = -1
    rw [hchain]
    calc
      _ = (‖c‖ : ℂ) / c *
        (q p (chartAt ℂ p (E.e (g z))) * deriv (chartAt ℂ p ∘ E.e) (g z) ^ 2) *
        (((-Complex.I / s) * g z) ^ 2) := by change (‖c‖ : ℂ) / c * q p (chartAt ℂ p (E.e (g z))) * _ = _; ring
      _ = -1 := by
        rw [hcoeff _ (hmaps hz) p hp, ← hsq, mul_pow, div_pow, neg_pow, Complex.I_sq]
        field_simp
  let D : FlatCylChart (fun p z => (‖c‖ : ℂ) / c * q p z) :=
    ⟨F, w, ℓ, hw, hℓ, hper, hinj, hvert⟩
  refine ⟨D, ?_, ?_⟩
  · rw [D.image_annulus]
    change (E.e ∘ g) '' flatStrip w = E.e '' E.dom
    calc
      _ = E.e '' (g '' flatStrip w) := (Set.image_image E.e g _).symm
      _ = _ := congrArg (fun U : Set ℂ => E.e '' U) hg
  · rw [D.mod_annulus, E.mod_eq]
    change ENNReal.ofReal (w / ℓ) = _
    congr 1
    dsimp [w, ℓ]
    field_simp [hs.ne', Real.pi_ne_zero]

end Thurston
