module

public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-! # Continuous square roots along a real interval -/

open Set Filter Topology

noncomputable section
namespace Thurston

/-- A continuous complex-valued function of a real parameter admits
a continuous square root, including at its zeros. -/
theorem exists_continuous_square_root_real {f : ℝ → ℂ} (hf : Continuous f) :
    ∃ g : ℝ → ℂ, Continuous g ∧ ∀ x, g x ^ 2 = f x := by
  classical
  haveI : LocallyPathConnectedSpace ℝ :=
    LocallyPathConnectedSpace.of_bases (fun _ => Metric.nhds_basis_ball)
      (fun x r hr => (convex_ball x r).isPathConnected ⟨x, Metric.mem_ball_self hr⟩)
  let U := f ⁻¹' ({0} : Set ℂ)ᶜ
  have hU : IsOpen U := hf.isOpen_preimage _ isClosed_singleton.isOpen_compl
  let C : Set (Set ℝ) := {V | ∃ x ∈ U, V = connectedComponentIn U x}
  have hRoot (V : C) : ∃ g : ℝ → ℂ, ContinuousOn g V.1 ∧ ∀ x ∈ V.1, g x ^ 2 = f x := by
    obtain ⟨x, hx, hV⟩ := V.2
    have hCon : IsConnected V.1 := hV ▸ isConnected_connectedComponentIn_iff.2 hx
    have hSub : V.1 ⊆ U := hV ▸ connectedComponentIn_subset U x
    have hOpen : IsOpen V.1 := hV ▸ hU.connectedComponentIn
    haveI : ContractibleSpace V.1 := hCon.isPreconnected.ordConnected.convex.contractibleSpace hCon.nonempty
    have hSimply : IsSimplyConnected V.1 := by unfold IsSimplyConnected; infer_instance
    obtain ⟨g, hg, hp⟩ := Complex.exists_continuousOn_pow_eq hSimply hOpen hf.continuousOn
      (fun ⟨y, hy, h⟩ => (hSub hy) h) (n := 2) (by decide)
    exact ⟨g, hg, fun x _ => hp x⟩
  choose r hr hPow using hRoot
  let component (x : ℝ) (hx : x ∈ U) : C :=
    ⟨connectedComponentIn U x, ⟨x, hx, rfl⟩⟩
  let g (x : ℝ) := if hx : x ∈ U then r (component x hx) x else 0
  have hG (x : ℝ) : g x ^ 2 = f x := by
    by_cases hx : x ∈ U
    · dsimp only [g]
      rw [dite_eq_left hx]
      exact hPow _ _ (mem_connectedComponentIn hx)
    · dsimp only [g]
      rw [dite_eq_right hx, zero_pow (by decide)]
      exact not_ne_iff.1 hx |>.symm
  refine ⟨g, continuous_iff_continuousAt.2 fun x => ?_, hG⟩
  by_cases hx : x ∈ U
  · have hcx : x ∈ (component x hx).1 := mem_connectedComponentIn hx
    have hN : (component x hx).1 ∈ 𝓝 x := hU.connectedComponentIn.mem_nhds hcx
    have hEq : g =ᶠ[𝓝 x] r (component x hx) := by
      filter_upwards [hN] with y hy
      have hyU : y ∈ U := connectedComponentIn_subset U x hy
      have hc : component y hyU = component x hx :=
        Subtype.ext (connectedComponentIn_eq hy).symm
      dsimp only [g]
      rw [dite_eq_left hyU, hc]
    exact ((hr (component x hx)).continuousAt hN).congr_of_eventuallyEq hEq
  · have hZero : f x = 0 := not_ne_iff.1 hx
    have hgZero : g x = 0 := dite_eq_right hx
    have hNorm (t : ℝ) : ‖g t‖ = Real.sqrt ‖f t‖ := by
      rw [← hG t, norm_pow, Real.sqrt_sq (norm_nonneg _)]
    change Tendsto g (𝓝 x) (𝓝 (g x))
    rw [hgZero, tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [hNorm]
    have hC : ContinuousAt (fun y => Real.sqrt ‖f y‖) x :=
      (Real.continuous_sqrt.comp (continuous_norm.comp hf)).continuousAt
    change Tendsto (fun y => Real.sqrt ‖f y‖) (𝓝 x) (𝓝 (Real.sqrt ‖f x‖)) at hC
    simpa only [hZero, norm_zero, Real.sqrt_zero] using hC

/-- The same square-root choice on a closed interval follows by
extending the function constantly at the two ends. -/
theorem exists_continuousOn_square_root_Icc {f : ℝ → ℂ} {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    ∃ g : ℝ → ℂ, ContinuousOn g (Icc a b) ∧ ∀ x ∈ Icc a b, g x ^ 2 = f x := by
  let R (x : ℝ) := min b (max a x)
  have hR : Continuous R := continuous_const.min (continuous_const.max continuous_id)
  have hMaps : ∀ x, R x ∈ Icc a b :=
    fun x => ⟨le_min hab (le_max_left _ _), min_le_left _ _⟩
  obtain ⟨g, hg, hEq⟩ := exists_continuous_square_root_real (hf.comp_continuous hR hMaps)
  refine ⟨g, hg.continuousOn, fun x hx => ?_⟩
  have hFix : R x = x := by simp [R, max_eq_right hx.1, min_eq_right hx.2]
  exact (hEq x).trans (congrArg f hFix)

end Thurston
