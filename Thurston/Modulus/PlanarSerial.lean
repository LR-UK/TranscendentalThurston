module

public import LiZhongQC.Ch01.S07_GeometricDefinition

@[expose] public section

/-! # Annulus moduli: the serial inequality and sharp `K`-QC distortion (planar level)

Convention of the manuscript: a cylinder of circumference `ℓ` and height `h` has modulus `h/ℓ`.
For the round annulus `{r₁ < |z| < r₂}` this is `log (r₂/r₁) / (2π)`. Li–Zhong's `dcModulus`
is `log (r₂/r₁)`, so we set `confMod B := dcModulus B / 2π`.

* `composition_i_finset`: the composition law for extremal length (Li–Zhong Theorem 3.3 (i)) for a
  finite family of curve families in pairwise disjoint open sets.
* `confMod_finset_sum_le` (**serial inequality**): if `B_i ⊆ B` (`i ∈ s`, `s` finite) are pairwise
  disjoint doubly connected domains, each separating the two complementary components of `B`, then
  `∑ Mod(B_i) ≤ Mod(B)`.
* `confMod_image_le_of_isKQC` (**sharp `K`-QC distortion**): `Mod(f B) ≤ K Mod(B)` and
  `Mod(B) ≤ K Mod(f B)` for `f` `K`-quasiconformal near `B̄`. The constant is the dilatation `K`
  itself (Li–Zhong Theorem 7.4).
-/

open Set LiZhongQC MeasureTheory
open scoped ENNReal Real

noncomputable section

namespace Thurston

/-- The composition law of extremal length for a finite family of curve families in pairwise
disjoint open sets. -/
theorem composition_i_finset {ι : Type*} (s : Finset ι) {D : ι → Set ℂ}
    (hD : ∀ i ∈ s, IsOpen (D i)) (hdisj : (s : Set ι).PairwiseDisjoint D) {Γ : Set LRCurve}
    {Γn : ι → Set LRCurve} (hΓ : ∀ i ∈ s, ∀ γ ∈ Γn i, γ.trace ⊆ D i)
    (hc : ∀ i ∈ s, ∀ γ' ∈ Γn i, ∃ γ ∈ Γ, γ'.Contains γ) :
    ∑ i ∈ s, (extremalLength (Γn i))⁻¹ ≤ (extremalLength Γ)⁻¹ := by
  have key : ∀ i ∈ s, ∀ ρ ∈ {ρ ∈ densitiesP0 univ | ∀ γ ∈ Γ, 1 ≤ γ.rhoLength ρ},
      (extremalLength (Γn i))⁻¹ ≤ ∫⁻ z in D i, ρ z ^ 2 := by
    intro n hn ρ hρ
    obtain ⟨⟨hρm, -, hρtop⟩, hρ1⟩ := hρ
    have hA := rhoArea_indicator_univ ρ (hD n hn).measurableSet
    have hfin : rhoArea ((D n).indicator ρ) univ < ⊤ :=
      (rhoArea_indicator_le ρ (D n) univ).trans_lt hρtop
    have h1 : 1 ≤ ⨅ γ' ∈ Γn n, γ'.rhoLength ((D n).indicator ρ) ^ 2 := by
      refine le_iInf₂ fun γ' hγ' => ?_
      obtain ⟨γ, hγ, hcont⟩ := hc n hn γ' hγ'
      rw [LRCurve.rhoLength_congr fun z hz => indicator_of_mem (hΓ n hn γ' hγ' hz) ρ]
      exact one_le_pow_of_one_le' ((hρ1 γ hγ).trans (LRCurve.rhoLength_le_of_contains hcont ρ)) 2
    have hle := le_extremalLengthIn isOpen_univ univ_nonempty (Γn n)
      (hρm.indicator (hD n hn).measurableSet) hfin
    rw [← hA, ENNReal.inv_le_iff_inv_le]
    calc (rhoArea ((D n).indicator ρ) univ)⁻¹ = 1 / rhoArea ((D n).indicator ρ) univ :=
          (one_div _).symm
      _ ≤ _ := ENNReal.div_le_div_right h1 _
      _ ≤ extremalLength (Γn n) := hle
  rw [eq3_3 Γ, inv_inv]
  refine le_iInf₂ fun ρ hρ => ?_
  calc ∑ i ∈ s, (extremalLength (Γn i))⁻¹ ≤ ∑ i ∈ s, ∫⁻ z in D i, ρ z ^ 2 :=
        Finset.sum_le_sum fun i hi => key i hi ρ hρ
    _ = ∫⁻ z in ⋃ i ∈ s, D i, ρ z ^ 2 :=
        (lintegral_biUnion_finset hdisj (fun i hi => (hD i hi).measurableSet) _).symm
    _ ≤ rhoArea ρ univ := lintegral_mono_set (subset_univ _)

/-- **Serial inequality** for `dcModulus` (finite families). -/
theorem dcModulus_finset_sum_le {ι : Type*} (s : Finset ι) {B : Set ℂ} {Bi : ι → Set ℂ}
    (hB : IsDoublyConnected B) (hBi : ∀ i ∈ s, IsDoublyConnected (Bi i))
    (hsub : ∀ i ∈ s, Bi i ⊆ B) (hdisj : (s : Set ι).PairwiseDisjoint Bi)
    (hsep : ∀ i ∈ s, SeparatesComplement (Bi i) B) :
    ∑ i ∈ s, dcModulus (Bi i) ≤ dcModulus B := by
  have h := composition_i_finset s (D := Bi) (fun i hi => (hBi i hi).1) hdisj
    (Γ := separatingCurves B) (Γn := fun i => separatingCurves (Bi i))
    (fun i _ γ hγ => (image_mono Ioo_subset_Icc_self).trans hγ.2.1)
    (fun i hi γ hγ => ⟨γ, cor_separatingCurves_subset (hsub i hi) (hsep i hi) hγ,
      cor_b_contains_refl γ⟩)
  calc ∑ i ∈ s, dcModulus (Bi i)
        = ∑ i ∈ s, ENNReal.ofReal (2 * π) * (extremalLength (separatingCurves (Bi i)))⁻¹ :=
          Finset.sum_congr rfl fun i hi => by rw [thm4_9_dcModulus_eq (hBi i hi), div_eq_mul_inv]
    _ = ENNReal.ofReal (2 * π) * ∑ i ∈ s, (extremalLength (separatingCurves (Bi i)))⁻¹ :=
          (Finset.mul_sum _ _ _).symm
    _ ≤ ENNReal.ofReal (2 * π) * (extremalLength (separatingCurves B))⁻¹ := by gcongr
    _ = dcModulus B := by rw [thm4_9_dcModulus_eq hB, div_eq_mul_inv]

/-- The conformal modulus in the manuscript's convention (height over circumference):
`Mod({r₁ < |z| < r₂}) = log (r₂/r₁) / (2π)`. It is `∞` for punctured discs and planes. -/
def confMod (B : Set ℂ) : ℝ≥0∞ := dcModulus B / ENNReal.ofReal (2 * π)

theorem confMod_annulus {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₂ : r₁ < r₂) :
    confMod (annulus r₁ r₂) = ENNReal.ofReal (Real.log (r₂ / r₁) / (2 * π)) := by
  rw [confMod, dcModulus_annulus h₁ h₂, ENNReal.ofReal_div_of_pos Real.two_pi_pos]

/-- **Serial inequality.** Pairwise disjoint doubly connected domains `B_i ⊆ B`, each separating
the two complementary components of `B`, satisfy `∑ Mod(B_i) ≤ Mod(B)`. -/
theorem confMod_finset_sum_le {ι : Type*} (s : Finset ι) {B : Set ℂ} {Bi : ι → Set ℂ}
    (hB : IsDoublyConnected B) (hBi : ∀ i ∈ s, IsDoublyConnected (Bi i))
    (hsub : ∀ i ∈ s, Bi i ⊆ B) (hdisj : (s : Set ι).PairwiseDisjoint Bi)
    (hsep : ∀ i ∈ s, SeparatesComplement (Bi i) B) :
    ∑ i ∈ s, confMod (Bi i) ≤ confMod B := by
  simp only [confMod, div_eq_mul_inv, ← Finset.sum_mul]
  gcongr
  exact dcModulus_finset_sum_le s hB hBi hsub hdisj hsep

/-- **Sharp `K`-QC distortion of annulus moduli.** If `f` is `K`-quasiconformal on `D ⊇ B̄`, then
`f(B)` is doubly connected and `Mod(B)/K ≤ Mod(f B) ≤ K Mod(B)`. -/
theorem confMod_image_le_of_isKQC {f : ℂ → ℂ} {D : Set ℂ} {K : ℝ} (hf : IsKQC f D K)
    {B : Set ℂ} (hB : IsDoublyConnected B) (hBD : closure (toExt B) ⊆ toExt D) :
    IsDoublyConnected (f '' B) ∧ confMod B ≤ ENNReal.ofReal K * confMod (f '' B) ∧
      confMod (f '' B) ≤ ENNReal.ofReal K * confMod B := by
  obtain ⟨h0, h1, h2⟩ := thm7_4_dcModulus_quasi_invariance hf hB hBD
  refine ⟨h0, ?_, ?_⟩
  · simp only [confMod, div_eq_mul_inv, ← mul_assoc]
    gcongr
  · simp only [confMod, div_eq_mul_inv, ← mul_assoc]
    gcongr

end Thurston
