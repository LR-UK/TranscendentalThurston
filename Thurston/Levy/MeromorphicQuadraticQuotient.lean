module

public import Thurston.Levy.QuadraticDivisor
public import Jacobians.Meromorphic.MeromorphicLiouville

@[expose] public section

/-! # The coordinate-independent phase used in the bordered index -/

open Set Function Filter Topology LiZhongQC Jacobians
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

/-- The chart weights cancel in the quotient of two quadratic
differentials. -/
theorem eventuallyEq_local_quadratic_div_quadratic
    {q r : X → ℂ → ℂ} (hq : IsDiffFamily 2 0 q) (hr : IsDiffFamily 2 0 r) (x : X) :
    (fun y : X => q y (chartAt ℂ y y) / r y (chartAt ℂ y y)) ∘
      (chartAt ℂ x).symm =ᶠ[𝓝 (chartAt ℂ x x)] fun z => q x z / r x z := by
  filter_upwards [(chartAt ℂ x).open_target.mem_nhds
    ((chartAt ℂ x).map_source (mem_chart_source ℂ x))] with z hz
  let y := (chartAt ℂ x).symm z
  let d := deriv (chartTransition y x) z
  have hy : y ∈ (chartAt ℂ y).source := mem_chart_source ℂ y
  have hd : d ≠ 0 := (s23_transition y x hz hy).2
  have hqz := hq.2 y x z hz hy
  have hrz := hr.2 y x z hz hy
  simp only [zpow_ofNat, pow_zero, mul_one] at hqz hrz
  change q x z = q y (chartAt ℂ y y) * d ^ 2 at hqz
  change r x z = r y (chartAt ℂ y y) * d ^ 2 at hrz
  change q y (chartAt ℂ y y) / r y (chartAt ℂ y y) = q x z / r x z
  rw [hqz, hrz]
  by_cases h : r y (chartAt ℂ y y) = 0
  · simp [h]
  · field_simp [h, hd]

/-- A quotient of compatible meromorphic quadratic coefficients is a
meromorphic scalar function. Its local order is the difference of the
two specified orders. -/
theorem exists_meromorphicFunction_quadratic_quotient
    {q r : X → ℂ → ℂ} (hq : IsDiffFamily 2 0 q) (hr : IsDiffFamily 2 0 r)
    (hqm : ∀ x, MeromorphicAt (q x) (chartAt ℂ x x))
    (hrm : ∀ x, MeromorphicAt (r x) (chartAt ℂ x x))
    (D E : LiZhongQC.Divisor X)
    (hD : ∀ x, meromorphicOrderAt (q x) (chartAt ℂ x x) = (D x : WithTop ℤ))
    (hE : ∀ x, meromorphicOrderAt (r x) (chartAt ℂ x x) = (E x : WithTop ℤ)) :
    ∃ F : Jacobians.MeromorphicFunction X,
      F.toFun = (fun x => q x (chartAt ℂ x x) / r x (chartAt ℂ x x)) ∧
      ∀ x, F.orderW x = ((D x - E x : ℤ) : WithTop ℤ) := by
  let f (x : X) := q x (chartAt ℂ x x) / r x (chartAt ℂ x x)
  have h (x : X) : f ∘ (chartAt ℂ x).symm =ᶠ[𝓝[≠] (chartAt ℂ x x)]
      fun z => q x z / r x z :=
    (eventuallyEq_local_quadratic_div_quadratic hq hr x).filter_mono nhdsWithin_le_nhds
  let F : Jacobians.MeromorphicFunction X := ⟨f, fun x => ((hqm x).div (hrm x)).congr (h x).symm⟩
  refine ⟨F, rfl, fun x => ?_⟩
  change meromorphicOrderAt (f ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) =
    ((D x - E x : ℤ) : WithTop ℤ)
  rw [meromorphicOrderAt_congr (h x)]
  change meromorphicOrderAt (q x / r x) (chartAt ℂ x x) = _
  rw [meromorphicOrderAt_div (hqm x) (hrm x), hD x, hE x]
  norm_cast

/-- The normalized representative of a meromorphic scalar function is
holomorphic and nonvanishing at a point of order zero. -/
theorem meromorphicFunction_holoRepr_regular_of_orderW_zero
    (F : Jacobians.MeromorphicFunction X) (x : X) (h₀ : F.orderW x = 0) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F.holoRepr x ∧ F.holoRepr x ≠ 0 := by
  have h₀' : F.orderAtPoint x = 0 := by
    change (F.orderW x).untop₀ = 0
    simp [h₀]
  have ha := F.analyticAt_holoRepr_chartPullback_of_orderNonneg h₀'.ge
  refine ⟨?_, ?_⟩
  · have hIM : IsManifold 𝓘(ℂ) 1 X := IsManifold.of_le le_top
    refine (mdifferentiableWithinAt_univ ..).mp ?_
    apply DifferentiableWithinAt.mdifferentiableWithinAt_of_comp_extChartAt_symm
    have hd : DifferentiableWithinAt ℂ (F.holoRepr ∘ (chartAt ℂ x).symm)
        univ (chartAt ℂ x x) := ha.differentiableWithinAt
    have hext : (extChartAt 𝓘(ℂ) x) x = chartAt ℂ x x := by simp [mfld_simps]
    have hextSymm : ⇑(extChartAt 𝓘(ℂ) x).symm = ⇑(chartAt ℂ x).symm := by
      funext z
      simp [mfld_simps]
    rw [hext, hextSymm]
    apply hd.mono
    simp [mfld_simps]
  · obtain ⟨V, hV, hx, hm, heq⟩ := F.exists_holoRepr_eq_NFOn x h₀'.ge
    have hVal := heq (chartAt ℂ x x) hx
    rw [(chartAt ℂ x).left_inv (mem_chart_source ℂ x),
      toMeromorphicNFOn_eq_toMeromorphicNFAt hm hx] at hVal
    rw [hVal]
    exact ((hm _ hx).meromorphicOrderAt_eq_zero_iff_toMeromorphicNFAt_ne_zero).1 h₀

end Thurston
