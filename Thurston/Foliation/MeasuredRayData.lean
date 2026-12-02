module

public import Thurston.Foliation.DenseSimpleCoordinates
public import Thurston.Foliation.CountableSimpleClasses
public import Thurston.Modulus.MarkedModulusPositivity
public import Thurston.Teichmuller.RayDichotomy
public import Mathlib.Topology.Metrizable.Real

@[expose] public section

/-! # The remaining measured-foliation data on the concrete marked model -/

open Set Filter Topology LiZhongQC
open scoped NNReal ENNReal Manifold ContDiff

noncomputable section

namespace Thurston.TeichM

universe u

variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S} {g : ℕ}
  (hg : HasGenus S g) (hex : ¬ IsExceptionalType g A.card 0)
  {o : TeichM S A hg hex}

/-- Continuity in the foliation variable at each fixed conformal
structure gives joint continuity, by the two-sided distortion bound. -/
theorem continuous_foliationNorm_of_continuous_right
    (h : ∀ x : TeichM S A hg hex, Continuous (foliationNorm hg hex (o := o) x)) :
    Continuous (fun p : TeichM S A hg hex × FiniteMF o => foliationNorm hg hex p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  let a := p.1
  have hd : Tendsto (fun q : TeichM S A hg hex × FiniteMF o => dist a q.1) (𝓝 p) (𝓝 0) := by
    have hd' : Continuous (fun q : TeichM S A hg hex × FiniteMF o => dist a q.1) :=
      continuous_const.dist continuous_fst
    simpa only [a, dist_self] using hd'.tendsto p
  have hN : Tendsto (fun q : TeichM S A hg hex × FiniteMF o => foliationNorm hg hex a q.2)
      (𝓝 p) (𝓝 (foliationNorm hg hex a p.2)) :=
    ((h a).tendsto p.2).comp (continuous_snd.tendsto p)
  have hLo := ((Real.continuous_exp.tendsto 0).comp (by simpa only [neg_zero] using hd.neg)).mul hN
  have hHi := ((Real.continuous_exp.tendsto 0).comp hd).mul hN
  simp only [Real.exp_zero, one_mul] at hLo hHi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hLo hHi (fun q => ?_) (fun q => ?_)
  · have hh := foliationNorm_le_exp_dist hg hex q.1 a q.2
    rw [dist_comm q.1 a] at hh
    have hh' := mul_le_mul_of_nonneg_left hh (Real.exp_pos (-dist a q.1)).le
    rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hh'
  · exact foliationNorm_le_exp_dist hg hex a q.1 q.2

/-- Intersection duality against a compact unit ball gives continuity
in the foliation variable at each fixed conformal structure. -/
theorem continuous_foliationNorm_of_intersection_duality
    (i : FiniteMF o → FiniteMF o → ℝ)
    (hi : Continuous fun p : FiniteMF o × FiniteMF o => i p.1 p.2)
    (hle : ∀ x H L, i H L ≤ foliationNorm hg hex x H * foliationNorm hg hex x L)
    (hdual : ∀ x H, ∃ L, foliationNorm hg hex x L ≤ 1 ∧ foliationNorm hg hex x H ≤ i H L)
    (x : TeichM S A hg hex) : Continuous (foliationNorm hg hex (o := o) x) := by
  rw [continuous_iff_continuousAt]
  intro H
  let N := foliationNorm hg hex (o := o) x
  change Tendsto N (𝓝 H) (𝓝 (N H))
  have hb (L : FiniteMF o) (hL : N L ≤ 1) : i H L ≤ N H := by
    calc
      i H L ≤ N H * N L := hle x H L
      _ ≤ N H * 1 := mul_le_mul_of_nonneg_left hL (foliationNorm_nonneg hg hex x H)
      _ = N H := mul_one _
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro r hr
    obtain ⟨L, hUnit, hL⟩ := hdual x H
    have h : Continuous fun K : FiniteMF o => i K L := hi.comp (continuous_id.prodMk continuous_const)
    refine ((h.tendsto H).eventually (Ioi_mem_nhds (hr.trans_le hL))).mono fun K hK =>
      (show r < i K L from hK).trans_le ((hle x K L).trans ?_)
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hUnit (foliationNorm_nonneg hg hex x K)
  · intro r hr
    let U := {L : FiniteMF o | N L ≤ 1}
    have hU : IsCompact U := isCompact_foliationNorm_unitBall hg hex x
    have he : ∀ᶠ K in 𝓝 H, ∀ L ∈ U, i K L < r :=
      hU.eventually_forall_of_forall_eventually fun L hL =>
        (hi.tendsto (H, L)).eventually (Iio_mem_nhds ((hb L hL).trans_lt hr))
    exact he.mono fun K hK => by
      obtain ⟨L, hL, hd⟩ := hdual x K
      exact hd.trans_lt (hK L hL)

/-- Marked simple classes supply a countable product of intersection
coordinates, so the finite foliation model is first countable. -/
theorem firstCountableTopology_finiteMF_of_positive_modulus
    [SecondCountableTopology S] (hpos : ∀ β : CurveRep A, curveMod β.loop ≠ 0) :
    FirstCountableTopology (FiniteMF o) := by
  change FirstCountableTopology {F : SimpleClass A → ℝ≥0∞ // F ∈ MF A ∧ teichNormSq o F ≠ ⊤}
  let _ : Countable (SimpleClass A) := countable_simpleClass_of_positive_modulus hpos
  let _ : FirstCountableTopology (SimpleClass A → ℝ≥0∞) := by infer_instance
  exact TopologicalSpace.Subtype.firstCountableTopology
    {F : SimpleClass A → ℝ≥0∞ | F ∈ MF A ∧ teichNormSq o F ≠ ⊤}

/-- Continuity of all intersection functions implies continuity in the
measured-foliation topology. The weighted simple curves recover the
coordinate functions because their values on finite foliations are finite. -/
theorem continuous_finiteMF_of_continuous_intersection {Z : Type*} [TopologicalSpace Z]
    (i : FiniteMF o → FiniteMF o → ℝ)
    (hfin : ∀ α : SimpleClass A, teichNormSq o (weightedCurve A 1 α) ≠ ⊤)
    (hcurves : ∀ F t α, i F (FiniteMF.weighted hfin t α) = (t : ℝ) * (F.1 α).toReal)
    (H : Z → FiniteMF o) (hH : ∀ L, Continuous (fun z => i (H z) L)) : Continuous H := by
  have hfinite (F : FiniteMF o) (α : SimpleClass A) : F.1 α ≠ ⊤ := by
    let m := Quotient.out (o : Teich S (A : Set S))
    have hm : normSq m F.1 ≠ ⊤ := by
      change teichNormSq (Quotient.mk _ m) F.1 ≠ ⊤
      rw [show Quotient.mk _ m = (o : Teich S (A : Set S)) from Quotient.out_eq o]
      exact F.2.2
    exact coordinate_ne_top_of_normSq_ne_top_of_nonexceptional hg hex m hm α
  apply continuous_induced_rng.2
  apply continuous_pi
  intro α
  have hL := ENNReal.continuous_ofReal.comp (hH (FiniteMF.weighted hfin 1 α))
  apply hL.congr
  intro z
  change ENNReal.ofReal (i (H z) (FiniteMF.weighted hfin 1 α)) = (H z).1 α
  rw [hcurves, NNReal.coe_one, one_mul, ENNReal.ofReal_toReal (hfinite (H z) α)]

/-- Supply the classical intersection pairing and its duality, together
with the identification of the differential directions with vertical
foliations. The concrete norm, distortion and compactness fields are
already provided by the finite foliation model. -/
def foliationDataOfFiniteMF
    {Q : Type*} [TopologicalSpace Q]
    (ray : Q → ℝ → TeichM S A hg hex) (vert : Q → FiniteMF o)
    (i : FiniteMF o → FiniteMF o → ℝ)
    (hcont : Continuous fun p : FiniteMF o × FiniteMF o => i p.1 p.2)
    (hfin : ∀ α : SimpleClass A, teichNormSq o (weightedCurve A 1 α) ≠ ⊤)
    (hzero : ∀ F, i F (FiniteMF.zero o) = 0)
    (hcurves : ∀ F t α, i F (FiniteMF.weighted hfin t α) = (t : ℝ) * (F.1 α).toReal)
    (hvertical : ∀ x y : TeichM S A hg hex, ∃ U : FiniteMF o,
      foliationNorm hg hex y U = 1 ∧ foliationNorm hg hex x U = Real.exp (-dist x y))
    (hray : Continuous fun p : Q × ℝ => ray p.1 p.2)
    (hgeod : ∀ q a b, 0 ≤ a → 0 ≤ b → dist (ray q a) (ray q b) = |a - b|)
    (hbase : ∀ q, ray q 0 = o)
    (honto : ∀ y, ∃ q, ray q (dist o y) = y)
    (hv : Continuous vert)
    (hvray : ∀ q s, 0 ≤ s → foliationNorm hg hex (ray q s) (vert q) = Real.exp (-s))
    (hle : ∀ x H L, i H L ≤ foliationNorm hg hex x H * foliationNorm hg hex x L)
    (hdual : ∀ x H, ∃ L, foliationNorm hg hex x L ≤ 1 ∧ foliationNorm hg hex x H ≤ i H L)
    (hadd : ∀ H H', i H H' = 0 → ∃ K, ∀ L, i K L = i H L + i H' L)
    {d : ℕ} (euclideanModel : FiniteMF o ≃ₜ (Fin d → ℝ)) :
    FoliationData (TeichM S A hg hex) (FiniteMF o) Q o := by
  obtain ⟨hi, hsym, hscale⟩ := FiniteMF.intersection_properties hfin i hcont hzero hcurves
  exact
    { N := foliationNorm hg hex
      i := i
      ray := ray
      vert := vert
      N_cont := continuous_foliationNorm_of_continuous_right hg hex
        (continuous_foliationNorm_of_intersection_duality hg hex i hcont hle hdual)
      N_nonneg := foliationNorm_nonneg hg hex
      lip := foliationNorm_le_exp_dist hg hex
      max := exists_foliationNorm_attaining_distortion hg hex hvertical
      compact := isCompact_foliationNorm_unitBall hg hex o
      ray_cont := hray
      geod := hgeod
      ray_zero := hbase
      surj := honto
      vert_cont := hv
      vert_ray := hvray
      i_nonneg := hi
      i_symm := hsym
      i_le := hle
      dual := hdual
      zero := ⟨FiniteMF.zero o, fun L => (hsym _ _).trans (hzero L)⟩
      scale := fun c hc H => ⟨H.scale ⟨c, hc⟩, fun L => hscale H L ⟨c, hc⟩⟩
      add := hadd
      euclideanDimension := d
      euclideanModel := euclideanModel
      continuous_of_intersection := continuous_finiteMF_of_continuous_intersection hg hex i hfin hcurves }

end Thurston.TeichM
