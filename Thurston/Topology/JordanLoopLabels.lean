module

public import Thurston.Topology.CoreLift

@[expose] public section

/-! # A marked point remains on the same side of a Jordan loop under homotopy -/

open Set Function Filter Complex Topology TauCeti unitInterval

noncomputable section

namespace Thurston

/-- A simple loop has a continuous logarithm around a point exactly when
that point lies outside its filled Jordan disc. -/
theorem exists_log_iff_notMem_filledHull_of_simple_loop
    (p : ℂ) (c : C(Circle, ℂ)) (hc : Injective c) :
    (∃ L : C(Circle, ℂ), ∀ t, exp (L t) = c t - p) ↔ p ∉ filledHull (range c) := by
  classical
  have hC := isCompact_range c.continuous
  rw [← hasContinuousLogOn_sub_iff_notMem_filledHull (a := p) hC.isClosed hC.isBounded,
    hasContinuousLogOn_iff]
  constructor
  · rintro ⟨L, hL⟩
    let E₀ : Circle → range c := fun t => ⟨c t, mem_range_self t⟩
    have hE₀c : Continuous E₀ := c.continuous.subtype_mk _
    have hE₀ : Bijective E₀ :=
      ⟨fun _ _ h => hc (congrArg Subtype.val h), fun ⟨_, t, ht⟩ => ⟨t, Subtype.ext ht⟩⟩
    let E := (Equiv.ofBijective E₀ hE₀).toHomeomorphOfContinuousClosed hE₀c hE₀c.isClosedMap
    let l (z : ℂ) : ℂ := if hz : z ∈ range c then L (E.symm ⟨z, hz⟩) else 0
    refine ⟨l, continuousOn_iff_continuous_domRestrict.2 ?_, ?_⟩
    · have hce : Continuous (L ∘ E.symm) := L.continuous.comp E.symm.continuous
      exact hce.congr fun z => by
        change L (E.symm z) = l (z : ℂ)
        simp only [l, dite_eq_left z.2]
    · intro z hz
      have he : c (E.symm ⟨z, hz⟩) = z := congrArg Subtype.val (E.apply_symm_apply ⟨z, hz⟩)
      simp only [l, dite_eq_left hz, hL, he]
  · rintro ⟨l, hl, he⟩
    exact ⟨⟨l ∘ c, hl.comp_continuous c.continuous (fun t => mem_range_self t)⟩,
      fun t => he _ (mem_range_self t)⟩

private theorem exists_log_of_homotopic_punctured {p : ℂ}
    {c d : C(Circle, {z : ℂ // z ≠ p})} (h : c.Homotopic d)
    (hc : ∃ L : C(Circle, ℂ), ∀ t, exp (L t) = (c t : ℂ) - p) :
    ∃ L : C(Circle, ℂ), ∀ t, exp (L t) = (d t : ℂ) - p := by
  obtain ⟨H⟩ := h
  obtain ⟨L, hL⟩ := hc
  let K : C(I × Circle, {z : ℂ // z ≠ 0}) :=
    ⟨fun q => ⟨(H q : ℂ) - p, sub_ne_zero.2 (H q).2⟩,
      ((continuous_subtype_val.comp H.continuous).sub continuous_const).subtype_mk _⟩
  have h0 (t : Circle) : K (0, t) =
      (⟨exp (L t), exp_ne_zero _⟩ : {z : ℂ // z ≠ 0}) := by
    apply Subtype.ext
    change (H.toFun (0, t) : ℂ) - p = exp (L t)
    rw [H.map_zero_left, hL]
  let M := Complex.isCoveringMap_exp.liftHomotopy K L h0
  have hM := Complex.isCoveringMap_exp.liftHomotopy_lifts K L h0
  refine ⟨⟨fun t => M (1, t), M.continuous.comp (continuous_const.prodMk continuous_id)⟩, ?_⟩
  intro t
  have h := congrArg Subtype.val (congrFun hM (1, t))
  change exp (M (1, t)) = (H.toFun (1, t) : ℂ) - p at h
  rwa [H.map_one_left] at h

/-- Free homotopy avoiding a marked point preserves whether that point
lies on the bounded side of a simple planar loop. -/
theorem mem_filledHull_iff_of_homotopic_punctured {p : ℂ}
    {c d : C(Circle, {z : ℂ // z ≠ p})} (h : c.Homotopic d)
    (hc : Injective c) (hd : Injective d) :
    p ∈ filledHull (range fun t => (c t : ℂ)) ↔
      p ∈ filledHull (range fun t => (d t : ℂ)) := by
  let C : C(Circle, ℂ) := ⟨fun t => (c t : ℂ), continuous_subtype_val.comp c.continuous⟩
  let D : C(Circle, ℂ) := ⟨fun t => (d t : ℂ), continuous_subtype_val.comp d.continuous⟩
  have eC := exists_log_iff_notMem_filledHull_of_simple_loop p C (Subtype.val_injective.comp hc)
  have eD := exists_log_iff_notMem_filledHull_of_simple_loop p D (Subtype.val_injective.comp hd)
  apply not_iff_not.mp
  exact eC.symm.trans (Iff.trans ⟨exists_log_of_homotopic_punctured h,
    exists_log_of_homotopic_punctured h.symm⟩ eD)

end Thurston
