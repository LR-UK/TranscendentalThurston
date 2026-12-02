module

public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Topology.MetricSpace.UniformConvergence
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.ConstantSpeed
public import Mathlib.Topology.EMetricSpace.VariationOnFromTo
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-! # Compactness of short loops (Stage 5.2, step 4)

The short-circle argument passes from circles of bounded background length to a uniformly
convergent subsequence.

* `isCompact_setOf_lipschitzWith`: in `C(X, Y)`, with `X` compact and `Y` compact metric, the
  `K`-Lipschitz maps form a compact set (Arzelà–Ascoli, `ArzelaAscoli.isCompact_of_equicontinuous`).
* `exists_tendsto_subseq_of_lipschitz`: a sequence of `K`-Lipschitz maps has a uniformly
  convergent subsequence with `K`-Lipschitz limit.
* `exists_lipschitz_reparam`: **the reparametrisation giving the common Lipschitz bound**. A
  continuous `g : [0,1] → Y` of variation `≤ L` factors as `g = g' ∘ φ`, with `φ` continuous,
  monotone, `φ 0 = 0`, `φ 1 = 1`, and `g'` `L`-Lipschitz on `[0,1]`. It uses Mathlib's natural
  parametrisation (unit speed) and the continuity of the variation function of a continuous path.
-/

open Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Thurston

variable {X : Type*} [MetricSpace X] [CompactSpace X] {Y : Type*} [MetricSpace Y] [CompactSpace Y]

/-- **Arzelà–Ascoli for Lipschitz maps.** -/
theorem isCompact_setOf_lipschitzWith (K : ℝ≥0) :
    IsCompact {γ : C(X, Y) | LipschitzWith K γ} := by
  refine ArzelaAscoli.isCompact_of_equicontinuous _ ?_ ?_
  · have hcl : IsClosed {g : X → Y | LipschitzWith K g} := by
      have : {g : X → Y | LipschitzWith K g} =
          ⋂ x : X, ⋂ y : X, {g : X → Y | edist (g x) (g y) ≤ K * edist x y} := by
        ext g; simp [LipschitzWith]
      rw [this]
      exact isClosed_iInter fun x => isClosed_iInter fun y =>
        isClosed_le ((continuous_apply x).edist (continuous_apply y)) continuous_const
    have hsub : ContinuousMap.toFun '' {γ : C(X, Y) | LipschitzWith K γ} =
        {g : X → Y | LipschitzWith K g} := by
      ext g
      constructor
      · rintro ⟨γ, hγ, rfl⟩; exact hγ
      · intro hg; exact ⟨⟨g, hg.continuous⟩, hg, rfl⟩
    rw [hsub]
    exact hcl.isCompact
  · exact (LipschitzWith.uniformEquicontinuous _ K fun γ => γ.2).equicontinuous

/-- **A sequence of `K`-Lipschitz maps has a uniformly convergent subsequence.** -/
theorem exists_tendsto_subseq_of_lipschitz {K : ℝ≥0} (γ : ℕ → C(X, Y))
    (hγ : ∀ n, LipschitzWith K (γ n)) :
    ∃ γlim : C(X, Y), LipschitzWith K γlim ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (γ ∘ φ) atTop (𝓝 γlim) := by
  obtain ⟨γlim, hmem, φ, hφ, hlim⟩ := (isCompact_setOf_lipschitzWith (X := X) (Y := Y) K).tendsto_subseq
    (x := γ) hγ
  exact ⟨γlim, hmem, φ, hφ, hlim⟩

omit [CompactSpace Y] in
/-- **Reparametrisation with a common Lipschitz bound.** A continuous path on `[0,1]` of variation
at most `L` is `g' ∘ φ`, with `g'` `L`-Lipschitz and `φ` a continuous monotone surjection of
`[0,1]`. -/
theorem exists_lipschitz_reparam {g : ℝ → Y} (hg : ContinuousOn g (Icc 0 1)) {L : ℝ}
    (hL : 0 ≤ L) (hV : eVariationOn g (Icc 0 1) ≤ ENNReal.ofReal L) :
    ∃ g' : ℝ → Y, LipschitzOnWith (Real.toNNReal L) g' (Icc 0 1) ∧
      ∃ φ : ℝ → ℝ, ContinuousOn φ (Icc 0 1) ∧ MonotoneOn φ (Icc 0 1) ∧
        MapsTo φ (Icc 0 1) (Icc 0 1) ∧ SurjOn φ (Icc 0 1) (Icc 0 1) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, g s = g' (φ s) := by
  set s : Set ℝ := Icc 0 1 with hs
  have h0 : (0 : ℝ) ∈ s := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ s := ⟨zero_le_one, le_rfl⟩
  have hbv : BoundedVariationOn g s := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hV
  set V := (eVariationOn g s).toReal with hVdef
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have hVL : V ≤ L := by
    rw [hVdef]; exact ENNReal.toReal_le_of_le_ofReal hL hV
  rcases hV0.eq_or_lt with hVz | hVpos
  · -- constant path
    have hconst : ∀ x ∈ s, g x = g 0 := fun x hx => by
      have h := eVariationOn.edist_le g hx h0
      have : eVariationOn g s = 0 := by
        rw [← ENNReal.ofReal_toReal hbv, ← hVdef, ← hVz, ENNReal.ofReal_zero]
      rw [this, nonpos_iff_eq_zero, edist_eq_zero] at h
      exact h
    refine ⟨fun _ => g 0, fun x _ y _ => by simp, id,
      continuousOn_id, monotoneOn_id,
      mapsTo_id _, surjOn_id _, fun x hx => hconst x hx⟩
  · set v := variationOnFromTo g s 0 with hv
    have hlb := hbv.locallyBoundedVariationOn
    have hvmono : MonotoneOn v s := variationOnFromTo.monotoneOn hlb h0
    have hvcont : ContinuousOn v s := by
      intro x hx
      have hsplit : s = (s ∩ Iic x) ∪ (s ∩ Ici x) := by
        ext y; simp only [mem_union, mem_inter_iff, mem_Iic, mem_Ici]
        constructor
        · intro hy; rcases le_total y x with h | h
          · exact Or.inl ⟨hy, h⟩
          · exact Or.inr ⟨hy, h⟩
        · rintro (⟨hy, -⟩ | ⟨hy, -⟩) <;> exact hy
      rw [hsplit, continuousWithinAt_union]
      exact ⟨hbv.continuousWithinAt_variationOnFromTo_inter_Iic h0 hx
          ((hg x hx).mono inter_subset_left),
        hbv.continuousWithinAt_variationOnFromTo_inter_Ici h0 hx
          ((hg x hx).mono inter_subset_left)⟩
    have hv0 : v 0 = 0 := variationOnFromTo.self _ _ _
    have hv1 : v 1 = V := by
      rw [hv, variationOnFromTo.eq_of_le _ _ zero_le_one, hVdef, hs, inter_self]
    have himage : v '' s = Icc 0 V := by
      apply subset_antisymm
      · rintro _ ⟨x, hx, rfl⟩
        exact ⟨hv0 ▸ hvmono h0 hx hx.1, hv1 ▸ hvmono hx h1 hx.2⟩
      · rw [← hv0, ← hv1]; exact intermediate_value_Icc zero_le_one hvcont
    set N := naturalParameterization g s 0 with hN
    have hunit := has_unit_speed_naturalParameterization g hlb h0
    rw [himage] at hunit
    have hNlip : LipschitzOnWith 1 N (Icc 0 V) := by
      have key : ∀ x ∈ Icc 0 V, ∀ y ∈ Icc 0 V, x ≤ y → edist (N x) (N y) ≤ edist x y := by
        intro x hx y hy hxy
        have h := eVariationOn.edist_le N (s := Icc 0 V ∩ Icc x y) ⟨hx, le_rfl, hxy⟩
          ⟨hy, hxy, le_rfl⟩
        rw [hunit hx hy, NNReal.coe_one, one_mul] at h
        rw [edist_dist x y, Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
        exact h
      intro x hx y hy
      rw [ENNReal.coe_one, one_mul]
      rcases le_total x y with h | h
      · exact key x hx y hy h
      · rw [edist_comm, edist_comm x]; exact key y hy x hx h
    refine ⟨fun τ => N (V * τ), ?_, fun x => v x / V, hvcont.div_const _, ?_, ?_, ?_, ?_⟩
    · intro x hx y hy
      have hx' : V * x ∈ Icc 0 V := ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
      have hy' : V * y ∈ Icc 0 V := ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩
      calc edist (N (V * x)) (N (V * y)) ≤ 1 * edist (V * x) (V * y) := hNlip hx' hy'
        _ = ENNReal.ofReal V * edist x y := by
          rw [one_mul, edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul,
            abs_of_nonneg hV0, ENNReal.ofReal_mul hV0]
        _ ≤ (Real.toNNReal L : ℝ≥0∞) * edist x y := by
          gcongr
          rw [ENNReal.ofReal]; exact_mod_cast Real.toNNReal_le_toNNReal hVL
    · intro x hx y hy hxy
      exact div_le_div_of_nonneg_right (hvmono hx hy hxy) hV0
    · intro x hx
      have := himage ▸ mem_image_of_mem v hx
      exact ⟨div_nonneg this.1 hV0, (div_le_one hVpos).2 this.2⟩
    · intro τ hτ
      obtain ⟨x, hx, hxv⟩ : V * τ ∈ v '' s := by
        rw [himage]; exact ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩
      exact ⟨x, hx, by simp only; rw [hxv]; field_simp⟩
    · intro x hx
      have h := edist_naturalParameterization_eq_zero hlb h0 hx
      rw [edist_eq_zero] at h
      simp only
      rw [mul_div_cancel₀ _ hVpos.ne']
      exact h.symm

end Thurston
