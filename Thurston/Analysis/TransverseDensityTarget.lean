module

public import Thurston.Analysis.TransverseDensityCharts
public import Thurston.Cylinder.SweptArea
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

@[expose] public section

/-! # Changing the target chart and measurability of the pulled-back covector -/

open Set Filter Function Complex Topology MeasureTheory LiZhongQC
open scoped ENNReal Manifold ContDiff

noncomputable section

namespace Thurston

/-- The totalised derivative also obeys the chain rule under a locally biholomorphic
target change when the inner function is continuous. -/
theorem fderiv_comp_holomorphic_target {g τ : ℂ → ℂ} {z : ℂ} (hg : ContinuousAt g z)
    (hτ : ∀ᶠ w in 𝓝 (g z), DifferentiableAt ℂ τ w)
    (hi : ∃ U ∈ 𝓝 (g z), InjOn τ U) :
    fderiv ℝ (τ ∘ g) z =
      (ContinuousLinearMap.mul ℝ ℂ (deriv τ (g z))).comp (fderiv ℝ g z) := by
  have hτd := hτ.self_of_nhds
  by_cases hd : DifferentiableAt ℝ g z
  · have hτr : HasFDerivAt τ (ContinuousLinearMap.mul ℝ ℂ (deriv τ (g z))) (g z) :=
      (hτd.hasDerivAt.hasFDerivAt.restrictScalars ℝ).congr_fderiv (by ext v; simp [mul_comm])
    exact (hτr.comp z hd.hasFDerivAt).fderiv
  · obtain ⟨s, hs, hsτ, -⟩ := MS.exists_holomorphic_localInverse
      (hτ.mono fun _ h => mdifferentiableAt_iff_differentiableAt.2 h) hi
    have hsd : DifferentiableAt ℝ s (τ (g z)) :=
      (hs.self_of_nhds.differentiableAt).restrictScalars ℝ
    have hnd : ¬ DifferentiableAt ℝ (τ ∘ g) z := by
      intro he
      apply hd
      apply (hsd.comp z he).congr_of_eventuallyEq
      filter_upwards [hg.eventually hsτ] with v hv
      exact hv.symm
    rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hnd,
      ContinuousLinearMap.comp_zero]

/-- A complex scaling in the target can be moved into the quadratic coefficient. -/
theorem pulledTransverseDensitySq_mul_target (q : ℂ) (D : ℂ →L[ℝ] ℂ) (c : ℂ) :
    pulledTransverseDensitySq q ((ContinuousLinearMap.mul ℝ ℂ c).comp D) =
      pulledTransverseDensitySq (q * c ^ 2) D := by
  obtain ⟨a, rfl⟩ := IsAlgClosed.exists_pow_nat_eq q zero_lt_two
  have h : (transverseCovector a).comp (ContinuousLinearMap.mul ℝ ℂ c) =
      transverseCovector (a * c) := by
    ext w
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', transverseCovector_apply]
    rw [mul_assoc]
  rw [← mul_pow, pulledTransverseDensitySq_of_sq, pulledTransverseDensitySq_of_sq,
    ← ContinuousLinearMap.comp_assoc, h]

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- In the common source and target chart domains the covector density can be
computed using any fixed target chart. -/
theorem transversePullbackDensity_in_target_chart {q : Y → ℂ → ℂ} (hq : IsHolQuadDiff q)
    {h : X → Y} (hh : Continuous h) (x : X) (y : Y) {z : ℂ}
    (hz : z ∈ (chartAt ℂ x).target) (hy : h ((chartAt ℂ x).symm z) ∈ (chartAt ℂ y).source) :
    let g := fun w => chartAt ℂ y (h ((chartAt ℂ x).symm w))
    transversePullbackDensity q h x z =
      ENNReal.ofReal (Real.sqrt (pulledTransverseDensitySq (q y (g z)) (fderiv ℝ g z))) := by
  intro g
  let x₀ := (chartAt ℂ x).symm z
  let y₀ := h x₀
  let τ := chartTransition y₀ y
  let V := (chartAt ℂ y).target ∩ (chartAt ℂ y).symm ⁻¹' (chartAt ℂ y₀).source
  have hV : IsOpen V := (chartAt ℂ y).symm.isOpen_inter_preimage (chartAt ℂ y₀).open_source
  have hgyz : g z = chartAt ℂ y y₀ := rfl
  have hgy : g z ∈ (chartAt ℂ y).target := (chartAt ℂ y).map_source hy
  have hgy₀ : (chartAt ℂ y).symm (g z) = y₀ := (chartAt ℂ y).left_inv hy
  have hgV : g z ∈ V := ⟨hgy, by
    change (chartAt ℂ y).symm (g z) ∈ (chartAt ℂ y₀).source
    rw [hgy₀]
    exact mem_chart_source ℂ y₀⟩
  have hVn : ∀ᶠ w in 𝓝 (g z), w ∈ V := hV.mem_nhds hgV
  have hτ : ∀ᶠ w in 𝓝 (g z), DifferentiableAt ℂ τ w :=
    hVn.mono fun w hw => s23_transition_differentiableAt y₀ y hw.1 hw.2
  have hτi : InjOn τ V := fun a ha b hb he =>
    (chartAt ℂ y).symm.injOn ha.1 hb.1 ((chartAt ℂ y₀).injOn ha.2 hb.2 he)
  have hc : ContinuousAt (fun w => h ((chartAt ℂ x).symm w)) z :=
    hh.continuousAt.comp ((chartAt ℂ x).continuousAt_symm hz)
  have hg : ContinuousAt g z :=
    ContinuousAt.comp (x := z) (f := fun w => h ((chartAt ℂ x).symm w))
      ((chartAt ℂ y).continuousAt hy) hc
  have hev : (fun w => chartAt ℂ y₀ (h ((chartAt ℂ x).symm w))) =ᶠ[𝓝 z] τ ∘ g := by
    filter_upwards [hc.eventually ((chartAt ℂ y).open_source.mem_nhds hy)] with w hw
    change chartAt ℂ y₀ (h ((chartAt ℂ x).symm w)) =
      chartAt ℂ y₀ ((chartAt ℂ y).symm (chartAt ℂ y (h ((chartAt ℂ x).symm w))))
    rw [(chartAt ℂ y).left_inv hw]
  have hq' : q y (g z) = q y₀ (chartAt ℂ y₀ y₀) * deriv τ (g z) ^ 2 := by
    have hq' := s26u_law hq y y₀ hgy hgV.2
    change q y (g z) = q y₀ (chartAt ℂ y₀ ((chartAt ℂ y).symm (g z))) * deriv τ (g z) ^ 2 at hq'
    rwa [hgy₀] at hq'
  unfold transversePullbackDensity
  rw [indicator_of_mem hz]
  change ENNReal.ofReal (Real.sqrt (pulledTransverseDensitySq (q y₀ (chartAt ℂ y₀ y₀))
    (fderiv ℝ (fun w => chartAt ℂ y₀ (h ((chartAt ℂ x).symm w))) z))) = _
  rw [hev.fderiv_eq, fderiv_comp_holomorphic_target hg hτ ⟨V, hV.mem_nhds hgV, hτi⟩,
    pulledTransverseDensitySq_mul_target, hq']

/-- The pulled-back covector density is measurable and satisfies the conformal overlap law. -/
theorem isDensityFamily_transversePullbackDensity {q : Y → ℂ → ℂ} (hq : IsHolQuadDiff q)
    {h : X → Y} (hh : Continuous h) : IsDensityFamily (transversePullbackDensity q h) := by
  classical
  refine ⟨fun x => ?_, fun x y => Eventually.of_forall (fun z hz hy =>
    isExactDensityFamily_transversePullbackDensity q h x y z hz hy)⟩
  let D := (chartAt ℂ x).target
  let F := fun w => h ((chartAt ℂ x).symm w)
  have hF : ContinuousOn F D := hh.comp_continuousOn (chartAt ℂ x).continuousOn_symm
  let U (y : Y) := D ∩ F ⁻¹' (chartAt ℂ y).source
  have hU (y : Y) : IsOpen (U y) :=
    hF.isOpen_inter_preimage (chartAt ℂ x).open_target (chartAt ℂ y).open_source
  have hUD : (⋃ y, U y) = D := by
    apply Subset.antisymm (iUnion_subset fun y => inter_subset_left)
    intro z hz
    exact mem_iUnion.2 ⟨F z, hz, mem_chart_source ℂ (F z)⟩
  obtain ⟨I, hI, hIU⟩ := TopologicalSpace.isOpen_iUnion_countable U hU
  have hloc (y : Y) : Measurable (fun z : U y => transversePullbackDensity q h x z) := by
    let g : ℂ → ℂ := fun z => chartAt ℂ y (F z)
    have hg : Continuous (fun z : U y => g z) :=
      (chartAt ℂ y).continuousOn.comp_continuous
        (hF.comp_continuous continuous_subtype_val fun z => z.2.1) (fun z => z.2.2)
    have hm := measurable_pulledTransverseDensitySq
      ((measurable_coeff_of_isHolQuadDiff hq y).comp hg.measurable)
      ((measurable_fderiv ℝ g).comp measurable_subtype_coe)
    have heq : (fun z : U y => transversePullbackDensity q h x z) = fun z : U y =>
      ENNReal.ofReal (Real.sqrt (pulledTransverseDensitySq (q y (g z)) (fderiv ℝ g z))) :=
      funext fun z : U y => transversePullbackDensity_in_target_chart hq hh x y z.2.1 z.2.2
    rw [heq]
    exact ENNReal.measurable_ofReal.comp hm.sqrt
  intro V hV
  let B := transversePullbackDensity q h x ⁻¹' V
  have hB (y : Y) : MeasurableSet (B ∩ U y) := by
    have h := (MeasurableEmbedding.subtype_coe (hU y).measurableSet).measurableSet_image.2
      ((hloc y) hV)
    convert h using 1
    ext z
    exact ⟨fun hz => ⟨⟨z, hz.2⟩, hz.1, rfl⟩, by rintro ⟨z, hz, rfl⟩; exact ⟨hz, z.2⟩⟩
  have hBD : MeasurableSet (B ∩ D) := by
    rw [← hUD, ← hIU, inter_iUnion₂]
    exact MeasurableSet.biUnion hI fun y _ => hB y
  have hm : MeasurableSet (B ∩ Dᶜ) := by
    have he : B ∩ Dᶜ = if (0 : ℝ≥0∞) ∈ V then Dᶜ else ∅ := by
      by_cases hzero : (0 : ℝ≥0∞) ∈ V
      all_goals
        ext z
        by_cases hz : z ∈ (chartAt ℂ x).target <;> simp [B, D, transversePullbackDensity, hz, hzero]
    rw [he]
    split
    · exact (chartAt ℂ x).open_target.isClosed_compl.measurableSet
    · exact MeasurableSet.empty
  simpa only [← inter_union_distrib_left, union_compl_self, inter_univ] using hBD.union hm

end Thurston
