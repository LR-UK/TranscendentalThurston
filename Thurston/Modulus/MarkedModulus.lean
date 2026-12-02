module

public import Thurston.Modulus.SerialFamily
public import Thurston.Teichmuller.LZBridge
public import Thurston.Teichmuller.TeichDist
public import LiZhongQC.Lemmas.S32wSymmExtPunctured

@[expose] public section

/-! # The modulus of a curve class on a marked structure; the Lipschitz bound

For a marked structure `m = (X, φ : S → X)` and a free loop `β` in `S ∖ A`, set

  `Mod_m(β) = markedMod A m β = Mod_{X ∖ φ(A)}(φ ∘ β)`,

the modulus `curveMod` (supremum over single embedded annuli) on the punctured carrier (maintainer decision 2026-11-27).

* `IsKQuasiconformal.restrictOpens`: a `K`-QC homeomorphism restricts to a `K`-QC homeomorphism
  between corresponding open subsurfaces.
* `markedMod_le_of_kComparable`: if `c : X₁ → X₂` is `K`-QC and `φ₂⁻¹ c φ₁` is isotopic to the
  identity relative to `A`, then `Mod_{m₁}(β) ≤ K Mod_{m₂}(β)`. With `K → e^{2 d(m₁, m₂)}` this is
  the Lipschitz bound (`lip`) of the ray interface for `N_X(F)² = sup_β i(F,β)² Mod_X(β)`.
* `markedMod_eq_of_equiv`: `Mod_m(β)` depends only on the point of Teichmüller space.
-/

universe u

open Set TopologicalSpace LiZhongQC TauCeti unitInterval
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

section Restrict

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y]
  [ChartedSpace ℂ Y]

/-- **Restriction of a `K`-QC homeomorphism to corresponding open subsurfaces.** -/
theorem IsKQuasiconformal.restrictOpens {K : ℝ} {c : X ≃ₜ Y} (hc : IsKQuasiconformal K c)
    (U : Opens X) (V : Opens Y) (h : ∀ x, x ∈ U ↔ c x ∈ V) :
    IsKQuasiconformal K (c.subtype h) := by
  refine ⟨hc.1, fun y => ?_⟩
  set c' := c.subtype h with hc'
  obtain ⟨hU1, -, -⟩ := s32w_opens_chart_facts U y
  obtain ⟨-, hV2, hV3⟩ := s32w_opens_chart_facts V (c' y)
  have hval : ∀ q : U, ((c' q : V) : Y) = c q := fun q => rfl
  have hsub : localDomain c' y ⊆ localDomain c (y : X) := by
    intro z hz
    obtain ⟨hzt, hzs⟩ := hz
    obtain ⟨hzt', hsymm⟩ := hU1 z hzt
    refine ⟨hzt', ?_⟩
    have h1 : c' ((chartAt ℂ y).symm z) ∈ (chartAt ℂ (c' y)).source := hzs
    rw [hV3] at h1
    simp only [mem_preimage, hval] at h1 ⊢
    rw [← hsymm]; exact h1
  have heq : EqOn (localExpr c' y) (localExpr c (y : X)) (localDomain c' y) := by
    intro z hz
    obtain ⟨-, hsymm⟩ := hU1 z hz.1
    simp only [localExpr, Function.comp_apply]
    rw [hV2]
    exact congrArg (fun w => chartAt ℂ (c (y : X)) (c w)) hsymm
  have ho : IsOpen (localDomain c' y) := isOpen_localDomain c'.continuous y
  exact ad_isKQC_congr (t3b_isKQC_restrict (hc.2 y) ho hsub) heq

end Restrict

variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] (A : Finset S)

/-- **The modulus of the class of `β` on the marked structure `m`** (single-annulus supremum). -/
def markedMod (m : MarkedStructure S) (β : C(Circle, puncturedOpens A)) : ℝ≥0∞ :=
  curveMod ((m.puncturedMarking A : C(puncturedOpens A, puncturedOpens (m.markImage A))).comp β)

variable {A}

theorem markedMod_congr (m : MarkedStructure S) {β β' : C(Circle, puncturedOpens A)}
    (h : β.Homotopic β') : markedMod A m β = markedMod A m β' :=
  curveMod_congr ((ContinuousMap.Homotopic.refl _).comp h)

theorem markedMod_reverse (m : MarkedStructure S) (β : C(Circle, puncturedOpens A)) :
    markedMod A m (reverseLoop β) = markedMod A m β := by
  unfold markedMod
  have h : (m.puncturedMarking A : C(puncturedOpens A, puncturedOpens (m.markImage A))).comp
      (reverseLoop β) = reverseLoop
        ((m.puncturedMarking A : C(puncturedOpens A, puncturedOpens (m.markImage A))).comp β) :=
    ContinuousMap.ext fun _ => rfl
  rw [h]
  exact curveMod_reverse _

/-- An isotopy relative to `A` gives a homotopy of the punctured surface from the identity to
the final map. -/
theorem homotopic_of_isotopicToIdRel {h : S ≃ₜ S} (hh : IsotopicToIdRel (A : Set S) h) :
    ∃ hp : C(puncturedOpens A, puncturedOpens A),
      (∀ x, (hp x : S) = h x) ∧ (ContinuousMap.id _).Homotopic hp := by
  obtain ⟨Φ, hΦA, hΦ1⟩ := hh
  have hmem : ∀ (t : I) (x : puncturedOpens A), Φ.toContinuousMap (t, x) ∈ puncturedOpens A :=
    fun t x => by
      have hx : (x : S) ∉ (A : Set S) := (LZBridge.mem_puncturedOpens_iff A x).1 x.2
      exact (LZBridge.mem_puncturedOpens_iff A _).2 (apply_not_mem_of_fixes hΦA t hx)
  let H : C(I × puncturedOpens A, puncturedOpens A) :=
    ⟨fun p => ⟨Φ.toContinuousMap (p.1, p.2), hmem p.1 p.2⟩,
      (Φ.toContinuousMap.continuous.comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  let hp : C(puncturedOpens A, puncturedOpens A) :=
    ⟨fun x => H (1, x), H.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hpv : ∀ x, (hp x : S) = h x := fun x => by
    rw [← hΦ1 x, AmbientIsotopy.final_apply]; rfl
  let HH : ContinuousMap.Homotopy (ContinuousMap.id (puncturedOpens A)) hp :=
    { toFun := H
      continuous_toFun := H.continuous
      map_zero_left := fun x => Subtype.ext (Φ.map_zero_left _)
      map_one_left := fun x => rfl }
  exact ⟨hp, hpv, ⟨HH⟩⟩

/-- **QC comparison of marked moduli** (the input for `lip`). -/
theorem markedMod_le_of_kComparable {K : ℝ} {m₁ m₂ : MarkedStructure S}
    (h : MarkedStructure.KComparable (A : Set S) K m₁ m₂) (β : C(Circle, puncturedOpens A)) :
    markedMod A m₁ β ≤ ENNReal.ofReal K * markedMod A m₂ β := by
  obtain ⟨c, hcK, hiso⟩ := h
  obtain ⟨hp, hpv, hhom⟩ := homotopic_of_isotopicToIdRel hiso
  -- `c` maps the marks to the marks
  have hcA : ∀ a ∈ A, c (m₁.marking a) = m₂.marking a := by
    intro a ha
    obtain ⟨Φ, hΦA, hΦ1⟩ := hiso
    have h1 := hΦ1 a
    rw [AmbientIsotopy.final_apply, hΦA 1 a ha] at h1
    have h2 : m₂.marking.symm (c (m₁.marking a)) = a := h1.symm
    calc c (m₁.marking a) = m₂.marking (m₂.marking.symm (c (m₁.marking a))) :=
          (m₂.marking.apply_symm_apply _).symm
      _ = m₂.marking a := by rw [h2]
  have hiff : ∀ x, x ∈ puncturedOpens (m₁.markImage A) ↔
      c x ∈ puncturedOpens (m₂.markImage A) := by
    intro x
    obtain ⟨y, rfl⟩ := m₁.marking.surjective x
    rw [LZBridge.mem_puncturedOpens_iff, LZBridge.mem_puncturedOpens_iff, m₁.mem_markImage]
    constructor
    · intro hy hc
      obtain ⟨z, hz⟩ : ∃ z, m₂.marking z = c (m₁.marking y) := m₂.marking.surjective _
      rw [← hz, m₂.mem_markImage] at hc
      apply hy
      have : m₁.marking y = m₁.marking z := c.injective (by rw [← hz, hcA z hc])
      rwa [m₁.marking.injective this]
    · intro hc hy
      exact hc (by rw [hcA y hy, m₂.mem_markImage]; exact hy)
  set c' := c.subtype hiff
  have hc'K : IsKQuasiconformal K c' := hcK.restrictOpens _ _ hiff
  have hdist := curveMod_le_mul_curveMod_comp hc'K
    ((m₁.puncturedMarking A : C(puncturedOpens A, puncturedOpens (m₁.markImage A))).comp β)
  refine hdist.trans (le_of_eq ?_)
  congr 1
  unfold markedMod
  refine curveMod_congr ?_
  -- `c' ∘ φ₁ ∘ β = φ₂ ∘ hp ∘ β`, and `hp ≃ id`
  have hfac : (c' : C(puncturedOpens (m₁.markImage A), puncturedOpens (m₂.markImage A))).comp
      ((m₁.puncturedMarking A : C(puncturedOpens A, puncturedOpens (m₁.markImage A))).comp β) =
      (m₂.puncturedMarking A : C(puncturedOpens A, puncturedOpens (m₂.markImage A))).comp
        (hp.comp β) := by
    ext t
    show c (m₁.marking (β t)) = m₂.marking (hp (β t))
    rw [hpv]
    show c (m₁.marking (β t)) = m₂.marking (m₂.marking.symm (c (m₁.marking (β t))))
    rw [Homeomorph.apply_symm_apply]
  rw [hfac]
  have : (hp.comp β).Homotopic β := by
    have := hhom.symm.comp (ContinuousMap.Homotopic.refl β)
    simpa using this
  exact (ContinuousMap.Homotopic.refl _).comp this

/-- `Mod_m(β)` is unchanged under biholomorphic equivalence of marked structures. -/
theorem markedMod_eq_of_equiv {m₁ m₂ : MarkedStructure S}
    (h : MarkedStructure.Equiv (A : Set S) m₁ m₂) (β : C(Circle, puncturedOpens A)) :
    markedMod A m₁ β = markedMod A m₂ β := by
  have hK : ∀ {n₁ n₂ : MarkedStructure S}, MarkedStructure.Equiv (A : Set S) n₁ n₂ →
      MarkedStructure.KComparable (A : Set S) 1 n₁ n₂ := fun {n₁ n₂} h' => by
    obtain ⟨c, hc⟩ := h'
    exact ⟨c.toHomeomorph, isKQuasiconformal_one_of_biholomorph c, hc⟩
  refine le_antisymm ?_ ?_
  · simpa using markedMod_le_of_kComparable (hK h) β
  · simpa using markedMod_le_of_kComparable (hK h.symm) β

open MarkedStructure in
/-- **The Lipschitz bound for marked moduli:** `Mod_{m₁}(β) ≤ e^{2 d(m₁,m₂)} Mod_{m₂}(β)`. With
`N_X(F)² = sup_β i(F,β)² Mod_X(β)` this gives `N_{m₁}(F) ≤ e^{d(m₁,m₂)} N_{m₂}(F)`. -/
theorem markedMod_le_exp_teichDist (m₁ m₂ : MarkedStructure S) (β : C(Circle, puncturedOpens A)) :
    markedMod A m₁ β ≤
      ENNReal.ofReal (Real.exp (2 * teichDist (A : Set S) m₁ m₂)) * markedMod A m₂ β := by
  have hE1 : 1 ≤ extDil (A : Set S) m₁ m₂ := one_le_extDil m₁ m₂
  have hE : Real.exp (2 * teichDist (A : Set S) m₁ m₂) = extDil (A : Set S) m₁ m₂ := by
    unfold teichDist
    rw [mul_div_cancel₀ _ two_ne_zero, Real.exp_log (lt_of_lt_of_le one_pos hE1)]
  rw [hE]
  set a := markedMod A m₁ β
  set b := markedMod A m₂ β
  have hall : ∀ K ∈ dilSet (A : Set S) m₁ m₂, a ≤ ENNReal.ofReal K * b := fun K hK =>
    markedMod_le_of_kComparable hK β
  by_cases hb : b = ⊤
  · rw [hb, ENNReal.mul_top (by simp; linarith)]; exact le_top
  obtain ⟨K₀, hK₀⟩ := dilSet_nonempty (A := (A : Set S)) m₁ m₂
  have ha : a ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb) (hall K₀ hK₀)
  have hreal : ∀ K ∈ dilSet (A : Set S) m₁ m₂, a.toReal ≤ K * b.toReal := fun K hK => by
    have hK1 : (0 : ℝ) ≤ K := le_trans zero_le_one (KComparable.one_le hK)
    have h := hall K hK
    rw [← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_toReal hb, ← ENNReal.ofReal_mul hK1] at h
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK1 ENNReal.toReal_nonneg)).1 h
  rw [← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_toReal hb,
    ← ENNReal.ofReal_mul (by linarith)]
  apply ENNReal.ofReal_le_ofReal
  rcases (ENNReal.toReal_nonneg (a := b)).eq_or_lt with h0 | hpos
  · have h := hreal K₀ hK₀
    rw [← h0, mul_zero] at h ⊢; exact h
  · have h : a.toReal / b.toReal ≤ extDil (A : Set S) m₁ m₂ :=
      le_csInf (dilSet_nonempty m₁ m₂) fun K hK => (div_le_iff₀ hpos).2 (hreal K hK)
    rwa [div_le_iff₀ hpos] at h

end Thurston
