module

public import TauCeti.MeasureTheory.Function.AreaFormula.Multiplicity
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Topology.Compactness.SigmaCompact

@[expose] public section

/-! # The area formula on an open set -/

open Set Filter Topology MeasureTheory
open scoped ContDiff ENNReal NNReal

namespace Thurston

/-- A continuously differentiable map on an open set satisfies the area
formula there, with extended cardinality for possibly infinite fibres. -/
theorem lintegral_normDet_fderiv_open_eq_lintegral_encard
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {U : Set E} (hU : IsOpen U) {f : E → E} (hf : ContDiffOn ℝ 1 f U) :
    ∫⁻ x in U, ENNReal.ofReal (fderiv ℝ f x).normDet =
      ∫⁻ y, ((U ∩ f ⁻¹' {y}).encard : ℝ≥0∞) := by
  let : LocallyCompactSpace U := hU.isOpenEmbedding_subtypeVal.locallyCompactSpace
  let L := CompactExhaustion.choice U
  let K (n : ℕ) : Set E := Subtype.val '' L n
  have hKc (n : ℕ) : IsCompact (K n) := (L.isCompact n).image continuous_subtype_val
  have hKU (n : ℕ) : K n ⊆ U := fun _ ⟨x, _, hx⟩ => hx ▸ x.2
  have hKm : Monotone K := fun _ _ h => image_mono (L.subset h)
  have hKi : ⋃ n, K n = U := by
    ext x
    constructor
    · intro h
      obtain ⟨n, hn⟩ := mem_iUnion.1 h
      exact hKU n hn
    · intro hx
      obtain ⟨n, hn⟩ := L.exists_mem ⟨x, hx⟩
      exact mem_iUnion.2 ⟨n, ⟨⟨x, hx⟩, hn, rfl⟩⟩
  have hKn (n : ℕ) {x : E} (hx : x ∈ K n) : K (n + 1) ∈ 𝓝 x := by
    obtain ⟨u, hu, rfl⟩ := hx
    exact mem_of_superset
      ((hU.isOpenEmbedding_subtypeVal.isOpenMap _ isOpen_interior).mem_nhds
        (mem_image_of_mem _ (L.subset_interior_succ n hu)))
      (image_mono interior_subset)
  let m (n : ℕ) (y : E) : ℝ≥0∞ := ((K n ∩ f ⁻¹' {y}).encard : ℝ≥0∞)
  have hm (n : ℕ) : AEMeasurable (m n) volume ∧
      (∫⁻ x in K n, ENNReal.ofReal (fderiv ℝ f x).normDet) = ∫⁻ y, m n y := by
    have hloc : LocallyLipschitzOn (K (n + 1)) f := by
      intro x hx
      obtain ⟨C, V, hV, hL⟩ := ((hf x (hKU _ hx)).contDiffAt
        (hU.mem_nhds (hKU _ hx))).exists_lipschitzOnWith
      exact ⟨C, V, nhdsWithin_le_nhds hV, hL⟩
    obtain ⟨C, hL⟩ := hloc.exists_lipschitzOnWith_of_compact (hKc (n + 1))
    obtain ⟨g, hg, he⟩ := hL.extend_finite_dimension
    have hs : NullMeasurableSet (K n) volume := (hKc n).isClosed.measurableSet.nullMeasurableSet
    have hcard (y : E) : K n ∩ g ⁻¹' {y} = K n ∩ f ⁻¹' {y} := by
      ext x
      simp only [mem_inter_iff, mem_preimage]
      exact and_congr_right fun hx => by rw [he (hKm (Nat.le_succ n) hx)]
    have ha := hg.aemeasurable_tsum_fiber hs (g := fun _ => 1) measurable_const
    have harea := hg.lintegral_normDet_fderiv_eq_lintegral_encard hs
    rw [InnerProductSpace.euclideanHausdorffMeasure_eq_volume] at ha harea
    refine ⟨?_, ?_⟩
    · simpa only [ENNReal.tsum_set_one, hcard, m] using ha
    · calc
        _ = ∫⁻ x in K n, ENNReal.ofReal (fderiv ℝ g x).normDet := by
          refine setLIntegral_congr_fun (hKc n).isClosed.measurableSet fun x hx => ?_
          have hV : ∀ᶠ y in 𝓝 x, y ∈ K (n + 1) := hKn n hx
          have hfg : f =ᶠ[𝓝 x] g := hV.mono fun _ hy => he hy
          rw [hfg.fderiv_eq]
        _ = _ := by simpa only [hcard, m] using harea
  have hsup (y : E) : (⨆ n, m n y) = ((U ∩ f ⁻¹' {y}).encard : ℝ≥0∞) := by
    let N := (U ∩ f ⁻¹' {y}).encard
    refine le_antisymm (iSup_le fun n => ENat.toENNReal_mono
      (encard_mono (inter_subset_inter_left _ (hKU n)))) ?_
    have hn (k : ℕ) (hk : (k : ℕ∞) ≤ N) : (k : ℝ≥0∞) ≤ ⨆ n, m n y := by
      obtain ⟨T, hT, hTk⟩ := exists_subset_encard_eq hk
      let T' : Set U := Subtype.val ⁻¹' T
      have hT' : T'.Finite := (finite_of_encard_le_coe hTk.le).preimage Subtype.val_injective.injOn
      obtain ⟨n, hTn⟩ := L.exists_superset_of_isCompact hT'.isCompact
      refine le_iSup_of_le n (ENat.natCast_le_toENNReal.2 (hTk ▸ encard_mono ?_))
      intro x hx
      exact ⟨⟨⟨x, (hT hx).1⟩, hTn hx, rfl⟩, (hT hx).2⟩
    change (N : ℝ≥0∞) ≤ _
    by_cases ht : N = ⊤
    · rw [ht, ENat.toENNReal_top, ← ENNReal.iSup_natCast]
      exact iSup_le fun k => hn k (ht ▸ le_top)
    · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 ht
      rw [← hk, ENat.toENNReal_coe]
      exact hn k hk.le
  calc
    _ = ⨆ n, ∫⁻ x in K n, ENNReal.ofReal (fderiv ℝ f x).normDet := by
      rw [← hKi, setLIntegral_iUnion_of_directed _ hKm.directed_le]
    _ = ⨆ n, ∫⁻ y, m n y := iSup_congr fun n => (hm n).2
    _ = ∫⁻ y, ⨆ n, m n y := (lintegral_iSup' (fun n => (hm n).1)
      (Eventually.of_forall fun y n k h =>
        ENat.toENNReal_mono (encard_mono (inter_subset_inter_left (f ⁻¹' {y}) (hKm h))))).symm
    _ = _ := lintegral_congr hsup

end Thurston
