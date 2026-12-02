module

public import Thurston.Teichmuller.QC
public import Thurston.Analysis.BeltramiTransition
public import Thurston.Analysis.KQCCongr
public import Thurston.Cylinder.ExteriorConformal
public import LiZhongQC.Ch06.S23_QCOnSurfaces

@[expose] public section

/-! # Quasiconformal chart expressions of an inverse-marked annulus (Q0002 step L4(d))

Let `h : X ≃ₜ Y` be `K`-quasiconformal (`IsKQuasiconformal`: its local expressions in the preferred
charts are `K`-quasiconformal) and let `e` be holomorphic and injective on an annulus (a conformal
annulus embedding). Then `F = h ∘ e` satisfies the local hypothesis of the circle bound
(`circle_wLength_le_annulusCoeff_loc`): near each point `z`, the expression of `F` in the preferred
chart at `F z` is `K`-quasiconformal on an open neighbourhood.

**Proof.** With `u = e z` and `ψ = φ_u ∘ e` (holomorphic and injective near `z`), the expression is
`localExpr h u ∘ ψ` there (`isKQC_comp_conformal`, `IsKQC.congr`). No gluing of quasiconformality
across charts is needed.

* `exists_local_isKQC_comp`.
-/

open Set Filter Topology LiZhongQC MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y]

/-- **The local hypothesis for an inverse-marked annulus.** -/
theorem exists_local_isKQC_comp {h : X ≃ₜ Y} {K : ℝ} (hh : IsKQuasiconformal K h) {e : ℂ → X}
    {r₁ r₂ : ℝ} (he_inj : InjOn e (annulus r₁ r₂))
    (he_holo : ∀ z ∈ annulus r₁ r₂, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e z) :
    ∀ z ∈ annulus r₁ r₂, ∃ N : Set ℂ, IsOpen N ∧ z ∈ N ∧
      N ⊆ (fun z' => h (e z')) ⁻¹' (chartAt ℂ (h (e z))).source ∧
      ∃ K' : ℝ, IsKQC (fun z' => chartAt ℂ (h (e z)) (h (e z'))) N K' := by
  intro z hz
  set u := e z with hu
  have hec : ContinuousOn e (annulus r₁ r₂) := fun z' hz' =>
    (he_holo z' hz').continuousAt.continuousWithinAt
  have hFc : ContinuousOn (fun z' => h (e z')) (annulus r₁ r₂) :=
    h.continuous.comp_continuousOn hec
  set N := (annulus r₁ r₂ ∩ e ⁻¹' (chartAt ℂ u).source) ∩
    (annulus r₁ r₂ ∩ (fun z' => h (e z')) ⁻¹' (chartAt ℂ (h u)).source) with hN
  have hNo : IsOpen N :=
    (hec.isOpen_inter_preimage (isOpen_annulus r₁ r₂) (chartAt ℂ u).open_source).inter
      (hFc.isOpen_inter_preimage (isOpen_annulus r₁ r₂) (chartAt ℂ (h u)).open_source)
  have hzN : z ∈ N := ⟨⟨hz, mem_chart_source ℂ u⟩, hz, mem_chart_source ℂ (h u)⟩
  set ψ : ℂ → ℂ := fun z' => chartAt ℂ u (e z') with hψ
  have hψd : DifferentiableOn ℂ ψ N := fun z' hz' => by
    have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (chartAt ℂ u ∘ e) z' :=
      (mdifferentiableAt_atlas (chart_mem_atlas ℂ u) hz'.1.2).comp z' (he_holo z' hz'.1.1)
    exact (mdifferentiableAt_iff_differentiableAt.1 h1).differentiableWithinAt
  have hψi : InjOn ψ N := fun a ha b hb hab =>
    he_inj ha.1.1 hb.1.1 ((chartAt ℂ u).injOn ha.1.2 hb.1.2 hab)
  have hψN : ψ '' N ⊆ localDomain h u := by
    rintro _ ⟨z', hz', rfl⟩
    refine ⟨(chartAt ℂ u).map_source hz'.1.2, ?_⟩
    show h ((chartAt ℂ u).symm (chartAt ℂ u (e z'))) ∈ (chartAt ℂ (h u)).source
    rw [(chartAt ℂ u).left_inv hz'.1.2]
    exact hz'.2.2
  have hcomp : IsKQC (localExpr h u ∘ ψ) N K :=
    isKQC_comp_conformal hNo hψd hψi hψN (hh.2 u)
  refine ⟨N, hNo, hzN, fun z' hz' => hz'.2.2, K, Thurston.IsKQC.congr hcomp fun z' hz' => ?_⟩
  show chartAt ℂ (h u) (h ((chartAt ℂ u).symm (chartAt ℂ u (e z')))) = chartAt ℂ (h u) (h (e z'))
  rw [(chartAt ℂ u).left_inv hz'.1.2]


/-- Local conformality of an inverse-marked annulus on one chart piece. -/
private theorem ae_conformal_piece [IsManifold 𝓘(ℂ) ω Y] {h : X ≃ₜ Y}
    {K : ℝ} (hh : IsKQuasiconformal K h) {E : Set X} (hE : IsConformalAEOn h E) {e : ℂ → X}
    {r₁ r₂ : ℝ} (he_inj : InjOn e (annulus r₁ r₂))
    (he_holo : ∀ z ∈ annulus r₁ r₂, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e z) (u : X) :
    ∀ᵐ z ∂volume, z ∈ (annulus r₁ r₂ ∩ e ⁻¹' (chartAt ℂ u).source) ∩
        (annulus r₁ r₂ ∩ (fun z' => h (e z')) ⁻¹' (chartAt ℂ (h u)).source) → e z ∈ E →
      DifferentiableAt ℝ (fun z' => chartAt ℂ (h (e z)) (h (e z'))) z ∧
        dzbar (fun z' => chartAt ℂ (h (e z)) (h (e z'))) z = 0 := by
  have hec : ContinuousOn e (annulus r₁ r₂) := fun z' hz' =>
    (he_holo z' hz').continuousAt.continuousWithinAt
  have hFc : ContinuousOn (fun z' => h (e z')) (annulus r₁ r₂) :=
    h.continuous.comp_continuousOn hec
  set N := (annulus r₁ r₂ ∩ e ⁻¹' (chartAt ℂ u).source) ∩
    (annulus r₁ r₂ ∩ (fun z' => h (e z')) ⁻¹' (chartAt ℂ (h u)).source) with hN
  have hNo : IsOpen N :=
    (hec.isOpen_inter_preimage (isOpen_annulus r₁ r₂) (chartAt ℂ u).open_source).inter
      (hFc.isOpen_inter_preimage (isOpen_annulus r₁ r₂) (chartAt ℂ (h u)).open_source)
  set ψ : ℂ → ℂ := fun z' => chartAt ℂ u (e z') with hψ
  have hψd : DifferentiableOn ℂ ψ N := fun z' hz' => by
    have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (chartAt ℂ u ∘ e) z' :=
      (mdifferentiableAt_atlas (chart_mem_atlas ℂ u) hz'.1.2).comp z' (he_holo z' hz'.1.1)
    exact (mdifferentiableAt_iff_differentiableAt.1 h1).differentiableWithinAt
  have hψi : InjOn ψ N := fun a ha b hb hab =>
    he_inj ha.1.1 hb.1.1 ((chartAt ℂ u).injOn ha.1.2 hb.1.2 hab)
  -- `∂_{z̄} = 0` for the local expression of `h`, then for its precomposition with `ψ`
  have hloc := (hE u).ae_dzbar (hh.2 u)
  have hcomp := ae_dzbar_comp_holo (F := localDomain h u ∩ (chartAt ℂ u).symm ⁻¹' E) hNo hψd hψi
    (by filter_upwards [hloc] with w hw hwF; exact hw hwF)
  filter_upwards [hcomp] with z hz hzN hzE
  have hψF : ψ z ∈ localDomain h u ∩ (chartAt ℂ u).symm ⁻¹' E := by
    refine ⟨⟨(chartAt ℂ u).map_source hzN.1.2, ?_⟩, ?_⟩
    · show h ((chartAt ℂ u).symm (chartAt ℂ u (e z))) ∈ (chartAt ℂ (h u)).source
      rw [(chartAt ℂ u).left_inv hzN.1.2]; exact hzN.2.2
    · show (chartAt ℂ u).symm (chartAt ℂ u (e z)) ∈ E
      rw [(chartAt ℂ u).left_inv hzN.1.2]; exact hzE
  obtain ⟨hd1, h01⟩ := hz hzN hψF
  -- the expression in the chart at `h u`
  have heq1 : (fun z' => chartAt ℂ (h u) (h (e z'))) =ᶠ[nhds z] localExpr h u ∘ ψ := by
    filter_upwards [hNo.mem_nhds hzN] with z' hz'
    show chartAt ℂ (h u) (h (e z')) =
      chartAt ℂ (h u) (h ((chartAt ℂ u).symm (chartAt ℂ u (e z'))))
    rw [(chartAt ℂ u).left_inv hz'.1.2]
  have hd2 : DifferentiableAt ℝ (fun z' => chartAt ℂ (h u) (h (e z'))) z :=
    hd1.congr_of_eventuallyEq heq1
  have h02 : dzbar (fun z' => chartAt ℂ (h u) (h (e z'))) z = 0 := by
    unfold dzbar; rw [heq1.fderiv_eq]; exact h01
  -- transfer to the preferred chart at `h (e z)`
  set y := h (e z) with hy
  have hys : y ∈ (chartAt ℂ (h u)).source := hzN.2.2
  have hyy : y ∈ (chartAt ℂ y).source := mem_chart_source ℂ y
  have hxt : chartAt ℂ (h u) y ∈ (chartAt ℂ (h u)).target := (chartAt ℂ (h u)).map_source hys
  have hxy : (chartAt ℂ (h u)).symm (chartAt ℂ (h u) y) ∈ (chartAt ℂ y).source := by
    rw [(chartAt ℂ (h u)).left_inv hys]; exact hyy
  have hτ : DifferentiableAt ℂ (chartTransition y (h u)) (chartAt ℂ (h u) y) :=
    (s23_transition y (h u) hxt hxy).1
  have heq2 : (fun z' => chartAt ℂ y (h (e z'))) =ᶠ[nhds z]
      chartTransition y (h u) ∘ fun z' => chartAt ℂ (h u) (h (e z')) := by
    filter_upwards [hNo.mem_nhds hzN] with z' hz'
    show chartAt ℂ y (h (e z')) =
      chartAt ℂ y ((chartAt ℂ (h u)).symm (chartAt ℂ (h u) (h (e z'))))
    rw [(chartAt ℂ (h u)).left_inv hz'.2.2]
  exact dzbar_eq_zero_of_eventuallyEq_comp heq2 hτ hd2 h02

/-- **Conformality of an inverse-marked annulus in preferred charts.** If `h` is quasiconformal and
conformal a.e. on `E` (`IsConformalAEOn`), and `e` is a conformal annulus embedding, then at almost
every `z` with `e z ∈ E` the expression of `h ∘ e` in the preferred chart at `h (e z)` is
differentiable with `∂_{z̄} = 0`. -/
theorem ae_conformal_pref [IsManifold 𝓘(ℂ) ω Y] {h : X ≃ₜ Y} {K : ℝ}
    (hh : IsKQuasiconformal K h) {E : Set X} (hE : IsConformalAEOn h E) {e : ℂ → X}
    {r₁ r₂ : ℝ} (he_inj : InjOn e (annulus r₁ r₂))
    (he_holo : ∀ z ∈ annulus r₁ r₂, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e z) :
    ∀ᵐ z ∂volume, z ∈ annulus r₁ r₂ → e z ∈ E →
      DifferentiableAt ℝ (fun z' => chartAt ℂ (h (e z)) (h (e z'))) z ∧
        dzbar (fun z' => chartAt ℂ (h (e z)) (h (e z'))) z = 0 := by
  have hec : ContinuousOn e (annulus r₁ r₂) := fun z' hz' =>
    (he_holo z' hz').continuousAt.continuousWithinAt
  have hFc : ContinuousOn (fun z' => h (e z')) (annulus r₁ r₂) :=
    h.continuous.comp_continuousOn hec
  set N : X → Set ℂ := fun u => (annulus r₁ r₂ ∩ e ⁻¹' (chartAt ℂ u).source) ∩
    (annulus r₁ r₂ ∩ (fun z' => h (e z')) ⁻¹' (chartAt ℂ (h u)).source) with hN
  have hNo : ∀ u, IsOpen (N u) := fun u =>
    (hec.isOpen_inter_preimage (isOpen_annulus r₁ r₂) (chartAt ℂ u).open_source).inter
      (hFc.isOpen_inter_preimage (isOpen_annulus r₁ r₂) (chartAt ℂ (h u)).open_source)
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable N hNo
  have hsub : annulus r₁ r₂ ⊆ ⋃ u ∈ T, N u := by
    rw [hTU]; intro z hz
    exact mem_iUnion.2 ⟨e z, ⟨hz, mem_chart_source ℂ (e z)⟩, hz, mem_chart_source ℂ (h (e z))⟩
  have hall : ∀ᵐ z ∂volume, ∀ u ∈ T, z ∈ N u → e z ∈ E →
      DifferentiableAt ℝ (fun z' => chartAt ℂ (h (e z)) (h (e z'))) z ∧
        dzbar (fun z' => chartAt ℂ (h (e z)) (h (e z'))) z = 0 :=
    (ae_ball_iff hTc).2 fun u _ => ae_conformal_piece hh hE he_inj he_holo u
  filter_upwards [hall] with z hz hzA hzE
  obtain ⟨u, huT, hzu⟩ := mem_iUnion₂.1 (hsub hzA)
  exact hz u huT hzu hzE
end Thurston
