module

public import Thurston.Obstruction.Perron
public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section

/-! # The recurrent blocks of the matrix of an entire map -/

open Set Function Relation Matrix Finset

namespace Thurston

/-- If returning arrows have weight at most one and at most one enters
each vertex, an obstruction must have a family of weight-one arrows.
Order the blocks by the number of vertices that can reach them. On the
first block with positive Perron coordinates, only returning arrows
contribute. At a maximal such coordinate the incoming weight is one. -/
theorem exists_nonempty_finset_of_unit_returning_arrows
    {ι : Type*} [Fintype ι] [Nonempty ι] {T : Matrix ι ι ℝ}
    (hpos : ∀ i j, 0 ≤ T i j)
    (hρ : 1 ≤ spectralRadius ℂ (T.map (↑) : Matrix ι ι ℂ))
    (hweight : ∀ i j, ReflTransGen (fun i j => T i j ≠ 0) j i → T i j ≤ 1)
    (hunique : ∀ j i k, ReflTransGen (fun i j => T i j ≠ 0) j i →
      ReflTransGen (fun i j => T i j ≠ 0) j k → T i j ≠ 0 → T k j ≠ 0 → i = k) :
    ∃ V : Finset ι, V.Nonempty ∧ ∀ j ∈ V, ∃ i ∈ V,
      T i j = 1 ∧ ReflTransGen (fun i j => T i j ≠ 0) j i := by
  classical
  let R (i j : ι) := T i j ≠ 0
  have hρ' : 1 ≤ spectralRadius ℂ (T.transpose.map (↑) : Matrix ι ι ℂ) := by
    change 1 ≤ spectralRadius ℂ (T.map (↑) : Matrix ι ι ℂ)ᵀ
    rwa [Matrix.spectralRadius_transpose]
  obtain ⟨a, ha, v, hv, hv₀, hvT⟩ :=
    exists_perron_vector_of_one_le_spectralRadius (T := T.transpose) (fun i j => hpos j i) hρ'
  have hrow (i : ι) : (∑ j, T j i * v j) = a * v i := by
    simpa only [Matrix.mulVec_apply_eq_sum, Matrix.transpose_apply, Pi.smul_apply, smul_eq_mul]
      using congrFun hvT i
  let anc (i : ι) := univ.filter fun j => ReflTransGen R j i
  let r (i : ι) := (anc i).card
  have hsub {i j : ι} (h : R i j) : anc i ⊆ anc j := by
    intro k hk
    exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hk).2.tail h⟩
  have hreturn {i j : ι} (h : R i j) (hr : r i = r j) : ReflTransGen R j i := by
    have he : anc i = anc j := Finset.eq_of_subset_of_card_le (hsub h) hr.ge
    have hj : j ∈ anc j := mem_filter.2 ⟨mem_univ _, ReflTransGen.refl⟩
    have hj' : j ∈ anc i := he.symm ▸ hj
    change j ∈ univ.filter (fun k => ReflTransGen R k i) at hj'
    exact (mem_filter.1 hj').2
  let S := univ.filter fun i => 0 < v i
  have hS : S.Nonempty := by
    have hex : ∃ i, v i ≠ 0 := by
      by_contra! h
      exact hv₀ (funext h)
    obtain ⟨i, hi⟩ := hex
    exact ⟨i, mem_filter.2 ⟨mem_univ _, lt_of_le_of_ne (hv i) hi.symm⟩⟩
  obtain ⟨i₀, hi₀, hrmin⟩ := Finset.exists_min_image S r hS
  let C := S.filter fun i => r i = r i₀
  have hC : C.Nonempty := ⟨i₀, mem_filter.2 ⟨hi₀, rfl⟩⟩
  obtain ⟨imax, himax, hmax⟩ := Finset.exists_max_image C v hC
  let V := C.filter fun i => v i = v imax
  refine ⟨V, ⟨imax, mem_filter.2 ⟨himax, rfl⟩⟩, ?_⟩
  intro i hVi
  obtain ⟨hiC, hiv⟩ := mem_filter.1 hVi
  have hvi : 0 < v i := (mem_filter.1 (mem_filter.1 hiC).1).2
  have hterm (j : ι) (h : T j i * v j ≠ 0) : j ∈ C ∧ ReflTransGen R i j := by
    have hj : R j i := fun hz => h (by rw [hz, zero_mul])
    have hvj : 0 < v j := lt_of_le_of_ne (hv j) (fun hz => h (by rw [← hz, mul_zero]))
    have hjS : j ∈ S := mem_filter.2 ⟨mem_univ _, hvj⟩
    have hle : r j ≤ r i := Finset.card_le_card (hsub hj)
    have hr : r j = r i₀ := le_antisymm (hle.trans_eq (mem_filter.1 hiC).2) (hrmin j hjS)
    exact ⟨mem_filter.2 ⟨hjS, hr⟩, hreturn hj (hr.trans (mem_filter.1 hiC).2.symm)⟩
  have hex : ∃ j, T j i * v j ≠ 0 := by
    by_contra! h
    have hzero := hrow i
    simp only [h, Finset.sum_const_zero] at hzero
    exact (mul_pos (lt_of_lt_of_le zero_lt_one ha) hvi).ne' hzero.symm
  obtain ⟨j, hj⟩ := hex
  obtain ⟨hjC, hjret⟩ := hterm j hj
  have hjR : R j i := fun h => hj (by rw [h, zero_mul])
  have hsingle : (∑ k, T k i * v k) = T j i * v j := by
    apply Finset.sum_eq_single j
    · intro k _ hkj
      by_contra h
      exact hkj (hunique i k j (hterm k h).2 hjret (fun he => h (by rw [he, zero_mul])) hjR)
    · exact fun h => (h (mem_univ _)).elim
  have heq : a * v i = T j i * v j := (hrow i).symm.trans hsingle
  have hw := hweight j i hjret
  have hvj_ge : v i ≤ v j := by
    calc
      v i ≤ a * v i := le_mul_of_one_le_left hvi.le ha
      _ = T j i * v j := heq
      _ ≤ v j := mul_le_of_le_one_left (hv j) hw
  have hvj : v j = v i := le_antisymm ((hmax j hjC).trans_eq hiv.symm) hvj_ge
  have hunit : T j i = 1 := by
    by_contra hne
    have hlt := mul_lt_of_lt_one_left (hvi.trans_le hvj_ge) (lt_of_le_of_ne hw hne)
    rw [← heq, hvj] at hlt
    exact hlt.not_ge (le_mul_of_one_le_left hvi.le ha)
  exact ⟨j, mem_filter.2 ⟨hjC, hvj.trans hiv⟩, hunit, hjret⟩

end Thurston
