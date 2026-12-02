module

public import Thurston.Teichmuller.BeltramiAtlas
public import Thurston.Teichmuller.Marked

@[expose] public section

/-! # The marking of the Beltrami surface (stage 2, step 5)

The identity `toSurface d : S → BeltramiSurface d` has local expression `w_x (· - c_x)` at `x`
(`localExpr_toSurface_eqOn`). Hence:

* `isKQuasiconformal_toSurface`: it is `K`-quasiconformal, with `K = (1 + k)/(1 - k)`;
* `ae_complexDilatation_localExpr_toSurface`: its complex dilatation in the chart at `x` is `μ x`
  almost everywhere;
* `BeltramiData.toMarkedStructure`: the marked structure `(BeltramiSurface d, id)`.
-/

universe u

open MeasureTheory Filter Set Function Complex LiZhongQC
open scoped Topology ComplexConjugate Manifold ContDiff

noncomputable section

namespace Thurston

namespace BeltramiData

variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] (d : BeltramiData S)

theorem chartAt_beltramiSurface (x : BeltramiSurface d) :
    chartAt ℂ x = d.newChart x := rfl

theorem toSurface_apply (x : S) : BeltramiSurface.toSurface d x = x := rfl

/-- The local expression of the marking at `x` is `w_x (· - c_x)`. -/
theorem localExpr_toSurface_eqOn (x : S) :
    EqOn (localExpr (BeltramiSurface.toSurface d) x) (fun z => d.sol x (z - centre x))
      (localDomain (BeltramiSurface.toSurface d) x) := by
  intro z hz
  show d.newChart x ((chartAt ℂ x).symm z) = _
  rw [newChart_apply, (chartAt ℂ x).right_inv hz.1]

theorem sub_centre_mem_unitDisc {x : S} {z : ℂ}
    (hz : z ∈ localDomain (BeltramiSurface.toSurface d) x) : z - centre x ∈ unitDisc := by
  have h := ((d.mem_newChart_source_iff x ((chartAt ℂ x).symm z)).1 hz.2).2
  rwa [(chartAt ℂ x).right_inv hz.1] at h

theorem one_le_K : 1 ≤ d.K := by
  rw [K, le_div_iff₀ (by linarith [d.k_lt_one])]
  linarith [d.k_nonneg]

/-- **The marking is `K`-quasiconformal.** -/
theorem isKQuasiconformal_toSurface :
    IsKQuasiconformal d.K (BeltramiSurface.toSurface d) := by
  refine ⟨d.one_le_K, fun x => ?_⟩
  have hD : IsOpen (localDomain (BeltramiSurface.toSurface d) x) :=
    isOpen_localDomain (BeltramiSurface.toSurface d).continuous x
  have hT : IsKQC (fun z : ℂ => z - centre x) (localDomain (BeltramiSurface.toSurface d) x) 1 :=
    isKQC_one_of_conformal hD ⟨(differentiable_id.sub_const _).differentiableOn,
      fun a _ b _ h => sub_left_injective h, rfl⟩
  have h := thm7_1_comp hT (d.isKQC_sol x) (by
    rintro _ ⟨z, hz, rfl⟩
    exact d.sub_centre_mem_unitDisc hz)
  rw [one_mul] at h
  exact ad_isKQC_congr h (d.localExpr_toSurface_eqOn x)

theorem isQuasiconformal_toSurface : IsQuasiconformal (BeltramiSurface.toSurface d) :=
  ⟨_, d.isKQuasiconformal_toSurface⟩

/-- **The dilatation of the marking** in the chart at `x` is `μ x` almost everywhere. -/
theorem ae_complexDilatation_localExpr_toSurface (x : S) :
    ∀ᵐ z ∂volume, z ∈ localDomain (BeltramiSurface.toSurface d) x →
      complexDilatation (localExpr (BeltramiSurface.toSurface d) x) z = d.μ x z := by
  have hD : IsOpen (localDomain (BeltramiSurface.toSurface d) x) :=
    isOpen_localDomain (BeltramiSurface.toSurface d).continuous x
  have hsol : ∀ᵐ z ∂volume, z - centre x ∈ unitDisc →
      complexDilatation (d.sol x) (z - centre x) = d.discCoeff x (z - centre x) :=
    (measurePreserving_sub_right volume (centre x)).quasiMeasurePreserving.ae
      (d.ae_complexDilatation_sol x)
  have hdae : ∀ᵐ z ∂volume, z - centre x ∈ unitDisc → DifferentiableAt ℝ (d.sol x) (z - centre x) :=
    (measurePreserving_sub_right volume (centre x)).quasiMeasurePreserving.ae
      (ae_imp_of_ae_restrict (thm9_3_differentiable_ae (d.isKQC_sol x)))
  filter_upwards [hsol, hdae] with z hz hzd hzD
  have heq : localExpr (BeltramiSurface.toSurface d) x =ᶠ[𝓝 z]
      (fun z => d.sol x (z - centre x)) :=
    Filter.eventuallyEq_of_mem (hD.mem_nhds hzD) (d.localExpr_toSurface_eqOn x)
  have hcd : complexDilatation (localExpr (BeltramiSurface.toSurface d) x) z =
      complexDilatation (fun z => d.sol x (z - centre x)) z := by
    simp only [complexDilatation, dz, dzbar, heq.fderiv_eq]
  rw [hcd]
  have h := complexDilatation_comp_conformal_right (f := fun z : ℂ => z - centre x)
    (g := d.sol x) (differentiableAt_id.sub_const _) (by simp)
    (hzd (d.sub_centre_mem_unitDisc hzD))
  simp only [Function.comp_def] at h
  rw [h, hz (d.sub_centre_mem_unitDisc hzD), discCoeff, sub_add_cancel]
  simp

/-- **The Beltrami surface as a marked structure**, marked by the identity. -/
def toMarkedStructure [IsManifold 𝓘(ℂ) 1 S] : MarkedStructure S where
  carrier := BeltramiSurface d
  marking := BeltramiSurface.toSurface d
  isQuasiconformal := d.isQuasiconformal_toSurface

end BeltramiData

end Thurston

end
