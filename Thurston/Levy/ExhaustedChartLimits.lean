module

public import Thurston.Levy.EventualChartLimits
public import Mathlib.Topology.Compactness.SigmaCompact

@[expose] public section

/-! # Holomorphic coefficient limits on domains with eventually available compact subsets -/

open Set Filter Topology Function MeasureTheory
open scoped ENNReal

noncomputable section
namespace Thurston

/-- Countably many limiting planar domains share one locally uniform
subsequence when each compact subset eventually has its holomorphic
chart coefficients and a common area bound. -/
theorem exists_common_subseq_of_exhausted_chart_bounds
    {J : Type*} [Countable J] (U : J → Set ℂ) (hU : ∀ i, IsOpen (U i))
    (F : ℕ → J → ℂ → ℂ) (C : J → ℝ≥0∞) (hCf : ∀ i, C i ≠ ⊤)
    (hF : ∀ i K, IsCompact K → K ⊆ U i →
      ∀ᶠ n in atTop, DifferentiableOn ℂ (F n i) K ∧
        (∫⁻ z in K, ‖F n i z‖ₑ) ≤ C i) :
    ∃ (σ : ℕ → ℕ) (Q : J → ℂ → ℂ), StrictMono σ ∧
      ∀ i, DifferentiableOn ℂ (Q i) (U i) ∧
        TendstoLocallyUniformlyOn (fun n => F (σ n) i) (Q i) atTop (U i) ∧
        (∫⁻ z in U i, ‖Q i z‖ₑ) ≤ C i := by
  classical
  let _ (i : J) : LocallyCompactSpace (U i) := (hU i).locallyCompactSpace
  let B (i : J) : CompactExhaustion (U i) := CompactExhaustion.choice _
  let V (i : J × ℕ) : Set ℂ := Subtype.val '' interior (B i.1 i.2)
  let K (i : J × ℕ) : Set ℂ := Subtype.val '' B i.1 i.2
  have hV (i : J × ℕ) : IsOpen (V i) :=
    (hU i.1).isOpenEmbedding_subtypeVal.isOpenMap _ isOpen_interior
  have hVK (i : J × ℕ) : V i ⊆ K i := image_mono interior_subset
  have hK (i : J × ℕ) : IsCompact (K i) := ((B i.1).isCompact i.2).image continuous_subtype_val
  have hKU (i : J × ℕ) : K i ⊆ U i.1 := fun _ ⟨x, _, e⟩ => e ▸ x.2
  have hcover (i : J) : (⋃ n, V (i, n)) = U i := by
    ext x
    constructor
    · intro h
      obtain ⟨n, hn⟩ := mem_iUnion.1 h
      exact hKU (i, n) (hVK (i, n) hn)
    · intro hx
      obtain ⟨n, hn⟩ := (B i).exists_mem ⟨x, hx⟩
      exact mem_iUnion.2 ⟨n + 1, mem_image_of_mem Subtype.val ((B i).subset_interior_succ n hn)⟩
  obtain ⟨σ, q, hσ, hq⟩ := exists_common_subseq_of_eventual_chart_bounds V hV
    (fun n i => F n i.1) (fun i => C i.1) (fun i => hCf i.1) (fun i =>
      (hF i.1 (K i) (hK i) (hKU i)).mono fun _ ⟨hhol, harea⟩ =>
        ⟨hhol.mono (hVK i), (lintegral_mono_set (hVK i)).trans harea⟩)
  have hAt (i : J) (x : ℂ) (hx : x ∈ U i) : ∃ n, x ∈ V (i, n) :=
    mem_iUnion.1 ((hcover i).symm ▸ hx)
  let Q (i : J) (x : ℂ) : ℂ := if hx : x ∈ U i then q (i, (hAt i x hx).choose) x else 0
  have hEq (i : J) (n : ℕ) : EqOn (Q i) (q (i, n)) (V (i, n)) := by
    intro x hx
    have hxU := hKU _ (hVK _ hx)
    let m := (hAt i x hxU).choose
    have hm : x ∈ V (i, m) := (hAt i x hxU).choose_spec
    have he : q (i, m) x = q (i, n) x :=
      tendsto_nhds_unique ((hq (i, m)).2.1.tendsto_at hm) ((hq (i, n)).2.1.tendsto_at hx)
    simpa only [Q, dite_eq_left hxU, m] using he
  refine ⟨σ, Q, hσ, fun i => ⟨?_, ?_, ?_⟩⟩
  · intro x hx
    obtain ⟨n, hn⟩ := hAt i x hx
    exact (((hq (i, n)).1.congr (hEq i n)).differentiableAt
      ((hV (i, n)).mem_nhds hn)).differentiableWithinAt
  · rw [← hcover i]
    exact tendstoLocallyUniformlyOn_iUnion (fun n => hV (i, n)) (fun n =>
      (hq (i, n)).2.1.congr_right (hEq i n).symm)
  · have hdir : Directed (· ⊆ ·) (fun n : ℕ => V (i, n)) :=
      Monotone.directed_le fun _ _ h => image_mono (interior_mono ((B i).subset h))
    rw [← hcover i, setLIntegral_iUnion_of_directed (fun z : ℂ => ‖Q i z‖ₑ) hdir]
    refine iSup_le fun n => ?_
    have he : (∫⁻ z in V (i, n), ‖Q i z‖ₑ) = (∫⁻ z in V (i, n), ‖q (i, n) z‖ₑ) :=
      setLIntegral_congr_fun (hV (i, n)).measurableSet (fun z hz => by rw [hEq i n hz])
    rw [he]
    exact (hq (i, n)).2.2.1

end Thurston
