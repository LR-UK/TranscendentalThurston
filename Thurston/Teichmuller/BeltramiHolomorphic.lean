module

public import Thurston.Teichmuller.BeltramiMarking

@[expose] public section

/-! # Holomorphy on the Beltrami surface (stage 2, step 6)

**Criterion** (`mdifferentiableAt_comp_toSurface_symm`). Let `G : S → Y` be continuous at `p`, and
let its chart expression `E = chartAt (G p) ∘ G ∘ (chartAt p)⁻¹` be quasiconformal on an open
`N ∋ chartAt p p` with complex dilatation `μ p` almost everywhere. Then `G`, read on the Beltrami
surface, is holomorphic at `p`.

**Proof.** In the new chart at `p`, the expression is `A ∘ w_p⁻¹` with `A = E (· + c_p)` near
`w_p 0`. `A` and `w_p` have the same dilatation `μ p (· + c_p)` almost everywhere, so
`differentiableOn_comp_invFunOn_of_dilatation_eq` applies.
-/

universe u

open MeasureTheory Filter Set Function Complex LiZhongQC
open scoped Topology ComplexConjugate Manifold ContDiff

noncomputable section

namespace Thurston

namespace BeltramiData

variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] (d : BeltramiData S)

theorem newChart_symm_apply (x : S) (v : ℂ) :
    (d.newChart x).symm v = (chartAt ℂ x).symm (invFunOn (d.sol x) unitDisc v + centre x) := by
  simp [newChart, shift, OpenPartialHomeomorph.coe_trans_symm, Homeomorph.addRight_symm]

theorem newChart_self (x : S) : d.newChart x x = d.sol x 0 := by
  rw [newChart_apply]
  simp [centre]

variable [IsManifold 𝓘(ℂ) 1 S]

/-- **Holomorphy criterion on the Beltrami surface.** -/
theorem mdifferentiableAt_comp_toSurface_symm {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y] {G : S → Y} {p : S} {N : Set ℂ} {K' : ℝ}
    (hGc : ContinuousAt G p)
    (hN : N ⊆ chartDomain (chartAt ℂ p) (chartAt ℂ (G p)) G) (hpN : chartAt ℂ p p ∈ N)
    (hqc : IsKQC (chartExpr (chartAt ℂ p) (chartAt ℂ (G p)) G) N K')
    (hμ : ∀ᵐ z ∂volume, z ∈ N →
      complexDilatation (chartExpr (chartAt ℂ p) (chartAt ℂ (G p)) G) z = d.μ p z) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (G ∘ (BeltramiSurface.toSurface d).symm)
      (BeltramiSurface.toSurface d p) := by
  set c := centre p with hc
  set E := chartExpr (chartAt ℂ p) (chartAt ℂ (G p)) G with hE
  set A : ℂ → ℂ := fun u => E (u + c) with hA
  set D : Set ℂ := (fun u => u + c) ⁻¹' N ∩ unitDisc with hD
  have hNo : IsOpen N := hqc.1
  have hDo : IsOpen D :=
    (hNo.preimage (continuous_id.add continuous_const)).inter Metric.isOpen_ball
  have hDΔ : D ⊆ unitDisc := inter_subset_right
  have h0D : (0 : ℂ) ∈ D := ⟨by simpa [hc, centre] using hpN, by simp [unitDisc]⟩
  -- `A` is quasiconformal on `D`
  have hT : IsKQC (fun u : ℂ => u + c) D 1 :=
    isKQC_one_of_conformal hDo ⟨(differentiable_id.add_const _).differentiableOn,
      fun a _ b _ h => add_right_cancel h, rfl⟩
  have hAqc : IsKQC A D K' := by
    have h := thm7_1_comp hT hqc (by rintro _ ⟨u, hu, rfl⟩; exact hu.1)
    rwa [one_mul] at h
  have hB : IsKQC (d.sol p) D d.K := t3b_isKQC_restrict (d.isKQC_sol p) hDo hDΔ
  -- equal dilatations
  have hEd : ∀ᵐ u ∂volume, u + c ∈ N → DifferentiableAt ℝ E (u + c) :=
    (measurePreserving_add_right volume c).quasiMeasurePreserving.ae
      (ae_imp_of_ae_restrict (thm9_3_differentiable_ae hqc))
  have hEμ : ∀ᵐ u ∂volume, u + c ∈ N → complexDilatation E (u + c) = d.μ p (u + c) :=
    (measurePreserving_add_right volume c).quasiMeasurePreserving.ae hμ
  have hAB : ∀ᵐ u ∂volume, u ∈ D → complexDilatation A u = complexDilatation (d.sol p) u := by
    filter_upwards [hEd, hEμ, d.ae_complexDilatation_sol p] with u h1 h2 h3 hu
    have h := complexDilatation_comp_conformal_right (f := fun u : ℂ => u + c) (g := E)
      (differentiableAt_id.add_const _) (by simp) (h1 hu.1)
    simp only [Function.comp_def] at h
    rw [show A = fun u => E (u + c) from rfl, h, h2 hu.1, h3 hu.2, discCoeff]
    simp [hc]
  have hhol := differentiableOn_comp_invFunOn_of_dilatation_eq hAqc hB hAB
  have hBo : IsOpen (d.sol p '' D) := t3b_isOpenMap (d.isKQC_sol p) hDΔ hDo
  have hmem : d.sol p 0 ∈ d.sol p '' D := mem_image_of_mem _ h0D
  -- the written-in-charts expression agrees with `A ∘ w_p⁻¹` near `w_p 0`
  have hinjΔ : InjOn (d.sol p) unitDisc := (d.isHomeomorphOnto_sol p).2.1
  have heq : EqOn (writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ) (BeltramiSurface.toSurface d p)
      (G ∘ (BeltramiSurface.toSurface d).symm)) (A ∘ invFunOn (d.sol p) D) (d.sol p '' D) := by
    rintro _ ⟨u, hu, rfl⟩
    have h1 : invFunOn (d.sol p) unitDisc (d.sol p u) = u := hinjΔ.leftInvOn_invFunOn (hDΔ hu)
    have h2 : invFunOn (d.sol p) D (d.sol p u) = u := (hinjΔ.mono hDΔ).leftInvOn_invFunOn hu
    simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend,
      modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl,
      OpenPartialHomeomorph.toFun_eq_coe, PartialEquiv.coe_trans_symm,
      PartialEquiv.refl_symm, PartialEquiv.refl_coe, Function.comp_apply, id_eq,
      OpenPartialHomeomorph.coe_toPartialEquiv_symm, h2]
    show chartAt ℂ (G p) (G ((d.newChart p).symm (d.sol p u))) = E (u + c)
    rw [newChart_symm_apply, h1]
    rfl
  rw [mdifferentiableAt_iff]
  refine ⟨hGc, ?_⟩
  have hd : DifferentiableAt ℂ (writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ) (BeltramiSurface.toSurface d p)
      (G ∘ (BeltramiSurface.toSurface d).symm)) (d.sol p 0) :=
    (hhol.differentiableAt (hBo.mem_nhds hmem)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hBo.mem_nhds hmem) heq)
  have hx : extChartAt 𝓘(ℂ) (BeltramiSurface.toSurface d p) (BeltramiSurface.toSurface d p) =
      d.sol p 0 := by
    rw [extChartAt_coe]
    simp only [modelWithCornersSelf_coe, Function.id_comp]
    exact d.newChart_self p
  rw [hx]
  exact hd.differentiableWithinAt

end BeltramiData

end Thurston

end
