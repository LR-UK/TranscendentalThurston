module

public import Thurston.Levy.CapCrossingLength
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

@[expose] public section

/-! # Subdividing a locally Lipschitz path into chart pieces -/

open Set Filter Metric Topology Function
open scoped NNReal

namespace Thurston

/-- A path lying locally in charts with Lipschitz expressions along
the parameter interval has a finite chart subdivision for its flat
length. -/
theorem exists_chart_subdivision_on_interval
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {a b : X} (γ : Path a b) {s t : ℝ} (hst : s ≤ t)
    (hloc : ∀ x ∈ Icc s t, ∃ (y : X) (U : Set ℝ), U ∈ 𝓝 x ∧
      γ.extend '' U ⊆ (chartAt ℂ y).source ∧
      ∃ K : ℝ≥0, LipschitzOnWith K (fun v : ℝ => chartAt ℂ y (γ.extend v)) (U ∩ Icc s t)) :
    ∃ (n : ℕ) (τ : Fin (n + 1) → ℝ) (y : Fin n → X),
      τ 0 = s ∧ τ (Fin.last n) = t ∧ Monotone τ ∧
      ∀ i : Fin n, γ.extend '' Icc (τ i.castSucc) (τ i.succ) ⊆ (chartAt ℂ (y i)).source ∧
        ∃ K : ℝ≥0, LipschitzOnWith K (fun v : ℝ => chartAt ℂ (y i) (γ.extend v))
          (Icc (τ i.castSucc) (τ i.succ)) := by
  let I := Icc s t
  choose y U hU hsrc hLip using fun x : I => hloc x x.2
  let V (t : I) := interior (U t)
  have hCover : I ⊆ ⋃ t : I, V t := fun t ht =>
    mem_iUnion.2 ⟨⟨t, ht⟩, mem_interior_iff_mem_nhds.2 (hU ⟨t, ht⟩)⟩
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric (c := V) isCompact_Icc
    (fun _ => isOpen_interior) hCover
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 ((t - s) / δ))
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans ((le_max_left _ _).trans_lt hn)
  have hstep : (t - s) / (n : ℝ) < δ := by
    apply (div_lt_iff₀ hn₀).2
    have h := (div_lt_iff₀ hδ).1 ((le_max_right _ _).trans_lt hn)
    linarith [mul_comm (n : ℝ) δ]
  let τ (i : Fin (n + 1)) : ℝ := s + (t - s) * ((i.val : ℝ) / n)
  have hs : τ 0 = s := by simp [τ]
  have ht : τ (Fin.last n) = t := by simp [τ, hn₀.ne']
  have hm : Monotone τ := fun _ _ hij => add_le_add_right
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Nat.cast_le.2 hij) hn₀.le)
      (sub_nonneg.2 hst)) _
  have hτ (i : Fin (n + 1)) : τ i ∈ I :=
    ⟨hs ▸ hm (Fin.zero_le i), ht ▸ hm (Fin.le_last i)⟩
  have hpiece (i : Fin n) : ∃ t : I, Icc (τ i.castSucc) (τ i.succ) ⊆ U t := by
    obtain ⟨x, hB⟩ := hball (τ i.castSucc) (hτ _)
    refine ⟨x, fun u hu => interior_subset (hB ?_)⟩
    rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hu.1)]
    have hdiff : τ i.succ - τ i.castSucc = (t - s) / (n : ℝ) := by
      simp only [τ, Fin.val_succ, Fin.val_castSucc, Nat.cast_succ]
      ring
    exact (sub_le_sub_right hu.2 _).trans_lt (hdiff ▸ hstep)
  choose t ht' using hpiece
  refine ⟨n, τ, fun i => y (t i), hs, ht, hm, fun i => ?_⟩
  obtain ⟨K, hK⟩ := hLip (t i)
  exact ⟨(image_mono (ht' i)).trans (hsrc (t i)), ⟨K, hK.mono
    (fun u hu => ⟨ht' i hu, (hτ i.castSucc).1.trans hu.1, hu.2.trans (hτ i.succ).2⟩)⟩⟩

end Thurston


