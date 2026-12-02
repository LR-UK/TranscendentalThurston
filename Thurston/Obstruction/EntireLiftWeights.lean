module

public import Thurston.Obstruction.ReturningMatrix
public import Thurston.Obstruction.GeometricMatrix
public import Thurston.Combinatorics.EntirePeriodicLabels

@[expose] public section

/-! # Degree-one lifts from an entire obstruction and its bounded-side labels -/

open Set Function Relation SurfaceDynamics
open scoped ENNReal

noncomputable section

namespace Thurston

/-- The bounded sides associated with the geometric lifts force unit
entries in a nonempty subfamily of an obstructing entire-map matrix.
Each such entry is contributed by a single degree-one lift. -/
theorem exists_unit_degree_predecessors_of_entire_obstruction
    {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
    {f : LocalMap S} {A : Finset S}
    (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (c : ι → CurveRep A)
    (hfinite : ∀ i j, thurstonMatrixExtended hA c i j ≠ ⊤)
    (hρ : 1 ≤ spectralRadius ℂ ((thurstonMatrix hA c).map (↑) : Matrix ι ι ℂ))
    (B : ι → Set S) (hfin : ∀ i, (B i).Finite) (hne : ∀ i, (B i).Nonempty)
    (hmap : ∀ i j, GeometricLiftsInClass hA 1 (c i) (c j) → MapsTo f.totalize (B i) (B j))
    (hdisj : ∀ j (a b : Σ i, GeometricLiftsInClass hA 1 (c i) (c j)),
      a ≠ b → Disjoint (B a.1) (B b.1)) :
    ∃ V : Finset ι, V.Nonempty ∧ ∀ j ∈ V, ∃ i ∈ V,
      ∃ L : GeometricLiftsInClass hA 1 (c i) (c j), L.1.choose.degree = 1 := by
  classical
  let L (i j : ι) := GeometricLiftsInClass hA 1 (c i) (c j)
  let T := thurstonMatrix hA c
  let R (i j : ι) := T i j ≠ 0
  let E (i j : ι) := Nonempty (L i j)
  have hTpos (i j : ι) : 0 ≤ T i j := ENNReal.toReal_nonneg
  have hzero (i j : ι) (h : ¬ E i j) : T i j = 0 := by
    letI : IsEmpty (L i j) := not_nonempty_iff.mp h
    change (∑' a : L i j, ((a.1.choose.degree : ℕ) : ℝ≥0∞)⁻¹).toReal = 0
    simp
  have hRE (i j : ι) : R i j ↔ E i j := by
    constructor
    · exact fun hr => not_not.mp (fun he => hr (hzero i j he))
    · rintro ⟨a⟩
      have ha : 0 < ((a.1.choose.degree : ℕ) : ℝ≥0∞)⁻¹ :=
        pos_iff_ne_zero.2 (ENNReal.inv_ne_zero.2 (by simp))
      have ht : 0 < thurstonMatrixExtended hA c i j := by
        change 0 < ∑' b : L i j, ((b.1.choose.degree : ℕ) : ℝ≥0∞)⁻¹
        exact ha.trans_le (ENNReal.le_tsum (f := fun b : L i j => ((b.1.choose.degree : ℕ) : ℝ≥0∞)⁻¹) a)
      exact (ENNReal.toReal_pos_iff.2 ⟨ht, lt_top_iff_ne_top.2 (hfinite i j)⟩).ne'
  have hret {i j : ι} (p : ReflTransGen R j i) : ReflTransGen E j i :=
    ReflTransGen.mono (fun i j => (hRE i j).1) j i p
  have hsame {i j : ι} (p : ReflTransGen R j i) (a b : L i j) : a = b := by
    have hsub := subsingleton_returning_lifts hfin hne hmap hdisj j
    have hab : (⟨i, a⟩ : Σ k, L k j) = ⟨i, b⟩ :=
      congrArg Subtype.val (hsub.allEq ⟨⟨i, a⟩, hret p⟩ ⟨⟨i, b⟩, hret p⟩)
    exact eq_of_heq (Sigma.mk.inj_iff.1 hab).2
  have hentry {i j : ι} (p : ReflTransGen R j i) (a : L i j) :
      T i j = (a.1.choose.degree : ℝ)⁻¹ := by
    change (∑' b : L i j, ((b.1.choose.degree : ℕ) : ℝ≥0∞)⁻¹).toReal = _
    rw [tsum_eq_single a (fun b hb => (hb (hsame p b a)).elim), ENNReal.toReal_inv]
    simp
  have hweight (i j : ι) (p : ReflTransGen R j i) : T i j ≤ 1 := by
    by_cases he : E i j
    · obtain ⟨a⟩ := he
      rw [hentry p a]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast a.1.choose.degree_pos)
    · rw [hzero i j he]
      exact zero_le_one
  have huniq (j i k : ι) (p : ReflTransGen R j i) (q : ReflTransGen R j k)
      (hi : R i j) (hk : R k j) : i = k := by
    obtain ⟨a⟩ := (hRE i j).1 hi
    obtain ⟨b⟩ := (hRE k j).1 hk
    have hsub := subsingleton_returning_lifts hfin hne hmap hdisj j
    exact congrArg (fun x : {x : Σ k, L k j // ReflTransGen E j x.1} => x.1.1)
      (hsub.allEq ⟨⟨i, a⟩, hret p⟩ ⟨⟨k, b⟩, hret q⟩)
  obtain ⟨V, hV, hpred⟩ := exists_nonempty_finset_of_unit_returning_arrows hTpos hρ hweight huniq
  refine ⟨V, hV, fun j hj => ?_⟩
  obtain ⟨i, hi, hunit, hreturn⟩ := hpred j hj
  obtain ⟨a⟩ := (hRE i j).1 (fun h => zero_ne_one (h.symm.trans hunit))
  refine ⟨i, hi, a, ?_⟩
  rw [hentry hreturn a] at hunit
  exact_mod_cast inv_eq_one.mp hunit

end Thurston
