module

public import Thurston.Challenge.ClassicalInputs
public import LiZhongQC.Ch06.S22_RiemannSurfaces

@[expose] public section

open Set Filter Function Topology Bundle LiZhongQC Jacobians Jacobians.Dolbeault
open scoped Manifold ContDiff

noncomputable section

namespace TranscendentalThurston

universe u
variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]

/-- The coefficients of a holomorphic one-form, extended by zero
outside the target of each preferred chart. -/
def oneFormCoefficients : HolomorphicOneForms S →ₗ[ℂ] (S → ℂ → ℂ) where
  toFun α x := (chartAt ℂ x).target.indicator (formCoeff (holToSection α) x)
  map_add' α β := by
    classical
    funext x z
    by_cases hz : z ∈ (chartAt ℂ x).target
    · simp only [indicator_of_mem hz, Pi.add_apply]
      exact congrFun (formCoeff_add (holToSection α) (holToSection β) x) z
    · simp only [indicator_of_notMem hz, Pi.add_apply, add_zero]
  map_smul' a α := by
    classical
    funext x z
    by_cases hz : z ∈ (chartAt ℂ x).target
    · simp only [indicator_of_mem hz, Pi.smul_apply, RingHom.id_apply]
      exact congrFun (formCoeff_smul a (holToSection α) x) z
    · simp only [indicator_of_notMem hz, Pi.smul_apply, smul_zero]

theorem oneFormCoefficients_apply (α : HolomorphicOneForms S) (x : S) (z : ℂ) :
    oneFormCoefficients α x z = (chartAt ℂ x).target.indicator (formCoeff (holToSection α) x) z := rfl

private theorem oneFormCoefficients_differential (α : HolomorphicOneForms S) :
    IsHolomorphicDifferential 1 univ (oneFormCoefficients α) := by
  refine ⟨fun x => ?_, fun a b x _ ha hb => ?_⟩
  · simp only [preimage_univ, inter_univ]
    constructor
    · apply ((coeffAt_analyticOn α x).differentiableOn).congr
      intro z hz
      rw [oneFormCoefficients_apply, indicator_of_mem hz, formCoeff_holToSection]
    · intro z hz
      exact (oneFormCoefficients_apply α x z).trans (indicator_of_notMem hz _)
  · have hza := (chartAt ℂ a).map_source ha
    have hzb := (chartAt ℂ b).map_source hb
    rw [oneFormCoefficients_apply, indicator_of_mem hza, oneFormCoefficients_apply,
      indicator_of_mem hzb, pow_one]
    unfold formCoeff
    rw [(chartAt ℂ a).left_inv ha, (chartAt ℂ b).left_inv hb]
    rw [symmL_frame_change ha hb, map_smul, smul_eq_mul, mul_comm]

private theorem exists_oneForm_of_coefficients {q : S → ℂ → ℂ}
    (hq : IsHolomorphicDifferential 1 univ q) :
    ∃ α : HolomorphicOneForms S, oneFormCoefficients α = q := by
  have hChart (x : S) : DifferentiableOn ℂ (q x) (chartAt ℂ x).target := by
    simpa only [preimage_univ, inter_univ] using (hq.1 x).1
  have hOff (x : S) : EqOn (q x) 0 (chartAt ℂ x).targetᶜ := by
    simpa only [preimage_univ, inter_univ] using (hq.1 x).2
  have hFamily : IsDiffFamily 1 0 q := by
    refine ⟨fun x z hz => hOff x hz, ?_⟩
    intro b a z hz hb
    have ha := (chartAt ℂ a).map_target hz
    have h := hq.2 a b ((chartAt ℂ a).symm z) (mem_univ _) ha hb
    rw [(chartAt ℂ a).right_inv hz, pow_one] at h
    simpa only [zpow_one, zpow_zero, mul_one] using
      (show q a z = q b (chartTransition b a z) * deriv (chartTransition b a) z from h)
  obtain ⟨σ, hσ⟩ := k22rr_coeff_section q hFamily
  have hAnalytic (x : S) : AnalyticAt ℂ (formCoeff σ x) (chartAt ℂ x x) :=
    ((hChart x).analyticAt ((chartAt ℂ x).open_target.mem_nhds
      ((chartAt ℂ x).map_source (mem_chart_source ℂ x)))).congr (by
        filter_upwards [(chartAt ℂ x).open_target.mem_nhds
          ((chartAt ℂ x).map_source (mem_chart_source ℂ x))] with z hz
        exact (hσ x z hz).symm)
  let α := holOfLocalRepAnalyticAt σ hAnalytic
  refine ⟨α, ?_⟩
  funext x z
  rw [oneFormCoefficients_apply]
  by_cases hz : z ∈ (chartAt ℂ x).target
  · rw [indicator_of_mem hz]
    exact hσ x z hz
  · rw [indicator_of_notMem hz]
    exact (hOff x hz).symm

private theorem oneFormCoefficients_injective :
    Injective (oneFormCoefficients : HolomorphicOneForms S →ₗ[ℂ] (S → ℂ → ℂ)) := by
  intro α β h
  have ha : oneFormCoefficients (α - β) = 0 := by rw [map_sub, h, sub_self]
  apply sub_eq_zero.mp
  by_contra hn
  obtain ⟨x, hx⟩ := Jacobians.Dolbeault.exists_localRep_self_ne_zero (α - β) hn
  have hz := congrFun (congrFun ha x) (chartAt ℂ x x)
  rw [oneFormCoefficients_apply, indicator_of_mem ((chartAt ℂ x).map_source (mem_chart_source ℂ x)),
    formCoeff_holToSection, Jacobians.Dolbeault.coeffAt_chartCenter] at hz
  exact hx hz

/-- The dimension in the challenge is the genus used for the
uniformisation and the marked finite-type criterion. -/
theorem genus_eq_native {g : ℕ} (hg : HasGenus S g) : genus S = g := by
  have hSet : {q : S → ℂ → ℂ | IsHolomorphicDifferential 1 univ q} =
      ((oneFormCoefficients (S := S)).range : Set (S → ℂ → ℂ)) := by
    ext q
    exact ⟨exists_oneForm_of_coefficients, fun ⟨α, h⟩ => h ▸ oneFormCoefficients_differential α⟩
  unfold genus
  rw [hSet, Submodule.span_eq]
  exact (LinearEquiv.ofInjective oneFormCoefficients oneFormCoefficients_injective).finrank_eq.symm.trans
    (k22rr_genus_eq hg)

end TranscendentalThurston


