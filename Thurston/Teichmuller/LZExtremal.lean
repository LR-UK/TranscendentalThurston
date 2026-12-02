module

public import Thurston.Teichmuller.LZBridge2
public import LiZhongQC.Lemmas.SchottkyDirectFinal
public import LiZhongQC.Lemmas.Thm321
public import LiZhongQC.Lemmas.FiniteTypeComparison
public import LiZhongQC.Lemmas.FiniteTypeTeichMetric

@[expose] public section

/-! # The equality clause: extremal comparisons are Teichmüller maps

Roadmap (`docs/STAGE3-TEICHMULLER-ROADMAP.md`), first deliverable: the equality clause for a
**specified** minimiser.

**Theorem** (`extremal_isTeichmullerMap`). Let `c : X₁ → X₂` be a `K`-quasiconformal comparison
in the marking class with `K` the extremal dilatation. Suppose also `d(m₁, m₂) > 0`. Then the
restriction `c'` of `c` to the punctured surfaces is an admissible Teichmüller map:
- its initial differential `q` is a nonzero integrable quadratic differential with at most simple
  poles at the punctures;
- `k = (K - 1)/(K + 1)`, so `K = (1 + k)/(1 - k)`;
- the complex dilatation is `k q̄/|q|` almost everywhere (`teichmullerMap_beltrami`).

**Proof.**
- Li–Zhong's existence theorem (`thm32_2_existence_gn`) gives a Teichmüller map `f₀` homotopic to
  `c'`. Since `d > 0`, it is not biholomorphic.
- Uniqueness (`thm32_1_uniqueness_gn`) gives `K[f₀] ≤ K[c']`, with equality forcing `c' = f₀`.
- `f₀` transfers back to a comparison in our model (`kComparable_of_lzComparison`), so
  `K ≤ K[f₀]`. Also `K[c'] ≤ K`, so equality holds.
- Finite area is `s82cmp_core_all`.
-/

universe u

open Set LiZhongQC
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

namespace MarkedStructure

open LZBridge

variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]

/-- **Extremal comparisons are Teichmüller maps** (the equality clause, specified minimiser). -/
theorem extremal_isTeichmullerMap {A : Finset S} {g : ℕ} (hg : HasGenus S g)
    (hex : ¬ IsExceptionalType g A.card 0) {m₁ m₂ : MarkedStructure S}
    (c : m₁.carrier ≃ₜ m₂.carrier) {K : ℝ} (hc : IsKQuasiconformal K c)
    (hiso : IsotopicToIdRel (A : Set S) ((m₁.marking.trans c).trans m₂.marking.symm))
    (hK : K = extDil (A : Set S) m₁ m₂) (hd : 0 < teichDist (A : Set S) m₁ m₂) :
    ∃ (c' : (m₁.toLZ A hg).X.carrier ≃ₜ (m₂.toLZ A hg).X.carrier) (k : ℝ)
      (q : (m₁.toLZ A hg).X.carrier → ℂ → ℂ) (q' : (m₂.toLZ A hg).X.carrier → ℂ → ℂ),
      (∀ y, m₂.toLZVal A hg (c' y) = c (m₁.toLZVal A hg y)) ∧ 0 < k ∧ K = (1 + k) / (1 - k) ∧
      IsAdmissibleTeichmullerMap (m₁.toLZ A hg).X.structure' c' q q' k ∧ quadDiffNorm q < ⊤ := by
  obtain ⟨c', hc'K, hhom, hrel⟩ := exists_lzComparison_of hg c hc hiso
  set F₀ := (m₁.toLZ A hg).X.structure' with hF₀
  set F₁ := (m₂.toLZ A hg).X.structure' with hF₁
  obtain ⟨f₀, hhom0, hcase⟩ := thm32_2_existence_gn hex F₀ F₁ c' ⟨K, hc'K⟩
  -- `f₀` is a comparison in the same class
  have hhomf : ContinuousMap.Homotopic
      (((m₁.toLZ A hg).marking.trans f₀ : puncturedOpens A ≃ₜ (m₂.toLZ A hg).X.carrier) :
        C(puncturedOpens A, (m₂.toLZ A hg).X.carrier))
      ((m₂.toLZ A hg).marking : C(puncturedOpens A, (m₂.toLZ A hg).X.carrier)) :=
    (ContinuousMap.Homotopic.comp hhom0.symm
      (ContinuousMap.Homotopic.refl ((m₁.toLZ A hg).marking :
        C(puncturedOpens A, (m₁.toLZ A hg).X.carrier)))).trans hhom
  have hK1 : 1 ≤ K := hc.1
  have hKle : ∀ K₀, IsKQCRS f₀ K₀ → K ≤ K₀ := fun K₀ hK₀ => by
    rw [hK]; exact extDil_le (kComparable_of_lzComparison hg hex f₀ hK₀ hhomf)
  rcases hcase with hbih | ⟨q, q', k, hadm⟩
  · -- `f₀` biholomorphic contradicts `d > 0`
    exfalso
    have h1 : K ≤ 1 := hKle 1 ((isKQCRS_one_iff f₀).2 hbih)
    have h2 : extDil (A : Set S) m₁ m₂ = 1 := by
      have := one_le_extDil (A := (A : Set S)) m₁ m₂; rw [hK] at h1; linarith
    simp [teichDist, h2] at hd
  · have hT := hadm.2
    obtain ⟨hbel, hmax⟩ := teichmullerMap_beltrami hT
    have hk0 : 0 ≤ k := hT.k_nonneg
    have hk1 : k < 1 := hT.k_lt_one
    set K₀ := (1 + k) / (1 - k) with hK₀
    have hK₀1 : 1 ≤ K₀ := (one_le_div (by linarith)).2 (by linarith)
    have hf₀K : IsKQCRS f₀ K₀ := utm_d_isKQCRS_of_maxDil hT.qc hK₀1 (le_of_eq hmax)
    have hKK₀ : K ≤ K₀ := hKle K₀ hf₀K
    -- uniqueness
    obtain ⟨hle, heq⟩ := thm32_1_uniqueness_gn hex F₀ F₁ hadm ⟨K, hc'K⟩ hhom0.symm
    have hc'max : maxDilatationRS c' ≤ ENNReal.ofReal K := maxDilatationRS_le hc'K
    have hmaxeq : maxDilatationRS c' = maxDilatationRS f₀ := by
      refine le_antisymm ?_ hle
      rw [hmax]
      exact hc'max.trans (ENNReal.ofReal_le_ofReal hKK₀)
    have hcf : ⇑c' = ⇑f₀ := heq hmaxeq
    have hc'f₀ : c' = f₀ := Homeomorph.ext (congrFun hcf)
    -- `K = K₀`
    have hKeq : K = K₀ := by
      refine le_antisymm hKK₀ ?_
      have h1 : ENNReal.ofReal K₀ ≤ ENNReal.ofReal K := by
        rw [← hmax, ← hmaxeq]; exact hc'max
      exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).1 h1
    have hkpos : 0 < k := by
      by_contra hk
      have hk' : k = 0 := le_antisymm (not_lt.1 hk) hk0
      have : K = 1 := by rw [hKeq, hK₀, hk']; norm_num
      have h2 : extDil (A : Set S) m₁ m₂ = 1 := by rw [← hK]; exact this
      simp [teichDist, h2] at hd
    subst hc'f₀
    have hfin := (s82cmp_core_all hex F₀ (m₂.toLZ A hg).X c' ⟨K, hc'K⟩ hadm hkpos
      (ContinuousMap.Homotopic.refl _)).1
    exact ⟨c', k, q, q', hrel, hkpos, hKeq, hadm, hfin⟩

/-- **Extremal comparisons exist**: the infimum defining the Teichmüller distance is attained. -/
theorem exists_extremal {A : Finset S} {g : ℕ} (hg : HasGenus S g)
    (hex : ¬ IsExceptionalType g A.card 0) (m₁ m₂ : MarkedStructure S) :
    ∃ c : m₁.carrier ≃ₜ m₂.carrier, IsKQuasiconformal (extDil (A : Set S) m₁ m₂) c ∧
      IsotopicToIdRel (A : Set S) ((m₁.marking.trans c).trans m₂.marking.symm) := by
  obtain ⟨h, hh, hhom, hd, -⟩ := ft_attained hex (m₁.toLZ A hg) (m₂.toLZ A hg)
  haveI : Nonempty (m₁.toLZ A hg).X.carrier :=
    @ConnectedSpace.toNonempty _ _ (m₁.toLZ A hg).X.connectedSpace
  set K := (maxDilatationRS h).toReal with hKdef
  have hK1 : 1 ≤ K := s29_m_one_le_toReal hh
  have hle : maxDilatationRS h ≤ ENNReal.ofReal K := by
    rw [hKdef, ENNReal.ofReal_toReal (s29_m_maxDilatationRS_ne_top hh)]
  obtain ⟨c, hc, hiso⟩ := kComparable_of_lzComparison hg hex h
    (utm_d_isKQCRS_of_maxDil hh hK1 hle) hhom
  -- `K` is the extremal dilatation
  have heq : teichDist (A : Set S) m₁ m₂ = Real.log K / 2 := by
    rw [teichDist_eq_teichDistanceFT hg hex, hd]; ring
  have hE1 := one_le_extDil (A := (A : Set S)) m₁ m₂
  have hlog : Real.log (extDil (A : Set S) m₁ m₂) = Real.log K := by
    simp only [teichDist] at heq; linarith
  have hKE : extDil (A : Set S) m₁ m₂ = K :=
    Real.log_injOn_pos (Set.mem_Ioi.2 (by linarith)) (Set.mem_Ioi.2 (by linarith)) hlog
  exact ⟨c, hKE ▸ hc, hiso⟩

end MarkedStructure

end Thurston

end
