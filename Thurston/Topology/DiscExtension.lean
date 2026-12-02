module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Order.LeftRightNhds

@[expose] public section

/-! # Compact embedded discs have a uniform injective enlargement -/

open Set Filter Metric Topology
noncomputable section

namespace Thurston

/-- A local homeomorphism that is injective on the closed unit disc
remains injective on a slightly larger closed disc. -/
theorem exists_larger_closedDisc_injOn_of_isLocalHomeomorph
    {X : Type*} [TopologicalSpace X] [T2Space X] {f : ℂ → X}
    (hf : IsLocalHomeomorph f) (hD : InjOn f (closedBall 0 1)) :
    ∃ r : ℝ, 1 < r ∧ InjOn f (closedBall 0 r) := by
  let Z : Set (ℂ × ℂ) := {p | f p.1 ≠ f p.2 ∨ p.1 = p.2}
  have hZ : IsOpen Z := by
    apply isOpen_iff_mem_nhds.2
    rintro ⟨x, y⟩ h
    change f x ≠ f y ∨ x = y at h
    rcases h with h | rfl
    · have hOpen : IsOpen {p : ℂ × ℂ | f p.1 ≠ f p.2} :=
        isOpen_ne_fun (hf.continuous.comp continuous_fst) (hf.continuous.comp continuous_snd)
      exact mem_of_superset (hOpen.mem_nhds h) (fun _ hp => Or.inl hp)
    · obtain ⟨e, hx, he⟩ := hf x
      have hn : e.source ×ˢ e.source ∈ 𝓝 (x, x) :=
        (e.open_source.prod e.open_source).mem_nhds ⟨hx, hx⟩
      refine mem_of_superset hn (fun p hp => ?_)
      by_cases h : f p.1 = f p.2
      · exact Or.inr ((he ▸ e.injOn) hp.1 hp.2 h)
      · exact Or.inl h
  let K := closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)
  let G : ℝ × (ℂ × ℂ) → ℂ × ℂ := fun u => (u.1 • u.2.1, u.1 • u.2.2)
  have hG : Continuous G := by fun_prop
  have hnear : ∀ᶠ r in 𝓝 (1 : ℝ), ∀ p ∈ K, (r • p.1, r • p.2) ∈ Z := by
    apply hK.eventually_forall_of_forall_eventually
    intro p hp
    have hz : p ∈ Z := by
      change f p.1 ≠ f p.2 ∨ p.1 = p.2
      by_cases he : f p.1 = f p.2
      · exact Or.inr (hD hp.1 hp.2 he)
      · exact Or.inl he
    exact (hZ.preimage hG).mem_nhds (by simpa [G] using hz)
  have hright : ∀ᶠ r in 𝓝[>] (1 : ℝ), r ∈ Ioi (1 : ℝ) := self_mem_nhdsWithin
  obtain ⟨r, hrmem, hrad⟩ := (hright.and (hnear.filter_mono nhdsWithin_le_nhds)).exists
  have hr : 1 < r := hrmem
  have hrpos : 0 < r := zero_lt_one.trans hr
  refine ⟨r, hr, fun x hx y hy he => ?_⟩
  have hscale (u : ℂ) (hu : u ∈ closedBall (0 : ℂ) r) :
      r⁻¹ • u ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 hrpos.le)]
    calc
      _ ≤ r⁻¹ * r := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hu) (inv_nonneg.2 hrpos.le)
      _ = 1 := inv_mul_cancel₀ hrpos.ne'
  have hxy := hrad (r⁻¹ • x, r⁻¹ • y) ⟨hscale x hx, hscale y hy⟩
  have hcancel (u : ℂ) : r • (r⁻¹ • u) = u := by rw [smul_smul, mul_inv_cancel₀ hrpos.ne', one_smul]
  change f (r • (r⁻¹ • x)) ≠ f (r • (r⁻¹ • y)) ∨ r • (r⁻¹ • x) = r • (r⁻¹ • y) at hxy
  simp only [hcancel] at hxy
  exact hxy.elim (fun h => (h he).elim) id

/-- Every open neighbourhood of the closed unit disc contains a
slightly larger closed disc. -/
theorem exists_larger_closedDisc_subset_of_isOpen {U : Set ℂ}
    (hU : IsOpen U) (hD : closedBall (0 : ℂ) 1 ⊆ U) :
    ∃ r : ℝ, 1 < r ∧ closedBall (0 : ℂ) r ⊆ U := by
  let G : ℝ × ℂ → ℂ := fun p => p.1 • p.2
  have hG : Continuous G := continuous_fst.smul continuous_snd
  have hnear : ∀ᶠ r in 𝓝 (1 : ℝ), ∀ z ∈ closedBall (0 : ℂ) 1, r • z ∈ U := by
    apply (isCompact_closedBall (0 : ℂ) 1).eventually_forall_of_forall_eventually
    intro z hz
    exact (hU.preimage hG).mem_nhds (by simpa [G] using hD hz)
  have hright : ∀ᶠ r in 𝓝[>] (1 : ℝ), r ∈ Ioi (1 : ℝ) := self_mem_nhdsWithin
  obtain ⟨r, hr, hrad⟩ := (hright.and (hnear.filter_mono nhdsWithin_le_nhds)).exists
  have hrpos : 0 < r := zero_lt_one.trans hr
  refine ⟨r, hr, fun z hz => ?_⟩
  have hnorm : r⁻¹ • z ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 hrpos.le)]
    calc
      _ ≤ r⁻¹ * r := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hz) (inv_nonneg.2 hrpos.le)
      _ = 1 := inv_mul_cancel₀ hrpos.ne'
  have h := hrad _ hnorm
  rwa [smul_smul, mul_inv_cancel₀ hrpos.ne', one_smul] at h

end Thurston
