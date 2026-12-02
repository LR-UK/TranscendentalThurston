module

public import Thurston.MS.NormalizedCompact
public import Thurston.MS.DECorrection

@[expose] public section

/-! # Uniform bound for the Douady–Earle correction at the origin

For `b` in the normalised family `𝓜_K` (`IsNormalizedQCDisc K b`: a homeomorphism of the
closed disc, `K`-QC inside, fixing `0`), the Douady–Earle correction satisfies
`T(b)(0) = E(∂(b⁻¹))(0)`. This point lies in a fixed compact subset of the open disc, uniformly
in `b` (`exists_bound_extension_zero`).

**Proof.**
- The boundary maps `∂(b⁻¹)` lie in a compact set `C` of bijections
  (`exists_isCompact_bdryMap`, applied to the inverses, which are again in `𝓜_K`).
- `φ ↦ E(φ)(0)` is continuous on bijections (`extension_continuousOn_pair`) and takes values in
  the open disc (`extension_mem_disk`).
- So the image of `C` is a compact subset of the open disc.

With conformal naturality this gives the uniform hyperbolic displacement bound of the
Earle–McMullen isotopy (maintainer's route, 2026-11-25).
-/

open Complex Set Metric Filter Topology

namespace Thurston.MS

/-- `φ ↦ E(φ)(0)` is continuous on the bijective continuous self-maps of the circle. -/
theorem continuousOn_extension_zero :
    ContinuousOn (fun φ : C(Circle, Circle) => extension φ 0)
      {φ : C(Circle, Circle) | Function.Bijective φ} := by
  intro φ₀ hφ₀
  obtain ⟨V, G, hV, hmem, hG, hEq⟩ := extension_continuousOn_pair 0 (by norm_num) φ₀ hφ₀
  have hpair : Continuous fun φ : C(Circle, Circle) => ((0 : ℂ), φ) := by fun_prop
  have hVφ : {φ : C(Circle, Circle) | ((0 : ℂ), φ) ∈ V} ∈ 𝓝 φ₀ :=
    hpair.continuousAt.preimage_mem_nhds (hV.mem_nhds hmem)
  have hGc : ContinuousAt (fun φ : C(Circle, Circle) => G ((0 : ℂ), φ)) φ₀ :=
    (hG.continuousAt (hV.mem_nhds hmem)).comp hpair.continuousAt
  have hval : extension φ₀ 0 = G ((0 : ℂ), φ₀) := hEq _ hmem hφ₀ (by norm_num)
  refine (hGc.continuousWithinAt).congr_of_eventuallyEq ?_ hval
  filter_upwards [nhdsWithin_le_nhds hVφ, self_mem_nhdsWithin] with φ hφV hφb
  exact hEq _ hφV hφb (by norm_num)

/-- **Uniform bound at the origin.** There is `r < 1` with `‖E(∂(b⁻¹))(0)‖ ≤ r` for every `b` in
the normalised family `𝓜_K`. -/
theorem exists_bound_extension_zero (K : ℝ) :
    ∃ r < 1, ∀ (f : ℂ → ℂ) (hf : IsNormalizedQCDisc K f),
      ‖extension (bdryMap (isNormalizedQCDisc_inv hf)) 0‖ ≤ r := by
  obtain ⟨C, hC, hCbij, hCmem⟩ := exists_isCompact_bdryMap K
  have hcont : ContinuousOn (fun φ : C(Circle, Circle) => ‖extension φ 0‖) C :=
    (continuousOn_extension_zero.mono fun φ hφ => hCbij φ hφ).norm
  have hlt : ∀ φ ∈ C, ‖extension φ 0‖ < 1 := fun φ hφ =>
    extension_mem_disk φ (hCbij φ hφ) φ.continuous 0 (by norm_num)
  rcases C.eq_empty_or_nonempty with hCe | hCne
  · refine ⟨0, by norm_num, fun f hf => ?_⟩
    have := hCmem _ (isNormalizedQCDisc_inv hf)
    rw [hCe] at this
    exact absurd this (Set.notMem_empty _)
  · obtain ⟨φ₀, hφ₀, hmax⟩ := hC.exists_isMaxOn hCne hcont
    refine ⟨‖extension φ₀ 0‖, hlt φ₀ hφ₀, fun f hf => ?_⟩
    exact hmax (hCmem _ (isNormalizedQCDisc_inv hf))

end Thurston.MS
