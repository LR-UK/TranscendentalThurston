module

public import Thurston.Teichmuller.LZBridge2
public import Thurston.Teichmuller.PullbackMap

@[expose] public section

/-! # Discharging the hyperbolicity inputs of descent (`DescentHyp`)

The maintainer's decision (STATUS, open point 5) keeps the hyperbolicity inputs explicit in the
reusable descent lemma and discharges them in the application.

**Theorem** (`descentHyp_of_spare`). Let the type `(g, |A|, 0)` be non-exceptional
(`2g - 2 + |A| > 0`), and suppose `f` has a **spare point**: some `q ∉ W_reg ∪ A`. Then
`DescentHyp A f` holds.

**Proof.**
- `X ∖ φ(A)` has a holomorphic disc cover by Li–Zhong's Fuchsian uniformisation
  (`exists_isHoloDiscCover_punctured`).
- At a frontier point `p` of `ψ(W_reg)`, take `B = ψ(A)` if `p ∉ ψ(A)`.
- If instead `p = ψ(a)`, take `B = ψ((A ∖ {a}) ∪ {q})`. It has `|A|` points, misses `p`, and
  misses `ψ(W_reg)`. This is the spare-point argument of `docs/MS-PLAN.md`.

**Theorem** (`descentHyp_of_nonexceptional`). The spare point is not needed (maintainer's
observation, 2026-11-26). Without one, `W_reg = S ∖ A`, so every frontier point of `ψ(W_reg)` is
an isolated marked puncture. Descent then uses the punctured isotopy extension
(`MS.exists_qc_ambientIsotopy_of_hasDeckLift_punctured`). Hence `DescentHyp` holds for every
non-exceptional type, and `PullbackHyp.of_nonexceptional` packages the standing hypotheses
without any hyperbolicity assumption.
-/

universe u

open Set LiZhongQC SurfaceDynamics
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

open MarkedStructure LZBridge

variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]

/-- A marked surface minus the image of `|A|` points has a holomorphic disc cover. -/
theorem MarkedStructure.exists_isHoloDiscCover_image {A : Finset S} {g : ℕ} (hg : HasGenus S g)
    (hex : ¬ IsExceptionalType g A.card 0) (n : MarkedStructure S) (s : Finset S)
    (hs : s.card = A.card) :
    ∃ π : ℂ → n.carrier, MS.IsHoloDiscCover (n.marking '' (s : Set S)) π := by
  classical
  have hP : (s.image n.marking).card = A.card := by
    rw [Finset.card_image_of_injective _ n.marking.injective, hs]
  obtain ⟨π, hπ⟩ := exists_isHoloDiscCover_punctured (X := LZBridge.closedRS n.carrier)
    (s.image n.marking) (hasGenus_of_homeomorph hg (X := LZBridge.closedRS n.carrier) n.marking)
    hP hex
  refine ⟨π, ?_⟩
  have e : (n.marking '' (s : Set S) : Set n.carrier) =
      ((s.image n.marking : Finset n.carrier) : Set n.carrier) := Finset.coe_image.symm
  rw [e]
  exact hπ

/-- **`DescentHyp` from a spare point** (non-exceptional type). -/
theorem descentHyp_of_spare {A : Finset S} {g : ℕ} (hg : HasGenus S g)
    (hex : ¬ IsExceptionalType g A.card 0) {f : LocalMap S}
    (hfwd : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    (hspare : ∃ q, q ∉ regDomain f (A : Set S) ∧ q ∉ A) :
    DescentHyp (A : Set S) f := by
  classical
  intro m m' _
  refine ⟨m.exists_isHoloDiscCover_image hg hex A rfl, Or.inl fun p _ => ?_⟩
  by_cases hpA : p ∈ m'.marking '' (A : Set S)
  · obtain ⟨a, ha, rfl⟩ := hpA
    obtain ⟨q, hqreg, hqA⟩ := hspare
    set s : Finset S := insert q (A.erase a) with hs
    have hqs : q ∉ A.erase a := fun h => hqA (Finset.mem_of_mem_erase h)
    have hcard : s.card = A.card := by
      rw [hs, Finset.card_insert_of_notMem hqs, Finset.card_erase_of_mem ha]
      have := Finset.card_pos.2 ⟨a, ha⟩
      omega
    obtain ⟨π, hπ⟩ := m'.exists_isHoloDiscCover_image hg hex s hcard
    refine ⟨m'.marking '' (s : Set S), π, ?_, ?_, hπ⟩
    · rintro ⟨b, hb, hab⟩
      have hba : b = a := m'.marking.injective hab
      subst hba
      rcases Finset.mem_insert.1 hb with h | h
      · exact hqA (h ▸ ha)
      · exact (Finset.notMem_erase b A) h
    · rw [Set.disjoint_left]
      rintro x hx ⟨b, hb, rfl⟩
      have hreg : b ∈ regDomain f (A : Set S) := by
        have := hx
        simp only [pbDomain, mem_preimage, Homeomorph.symm_apply_apply] at this
        exact this
      rcases Finset.mem_insert.1 hb with h | h
      · exact hqreg (h ▸ hreg)
      · exact not_mem_regDomain hfwd (Finset.mem_of_mem_erase h) hreg
  · obtain ⟨π, hπ⟩ := m'.exists_isHoloDiscCover_image hg hex A rfl
    refine ⟨m'.marking '' (A : Set S), π, hpA, ?_, hπ⟩
    rw [Set.disjoint_left]
    rintro x hx ⟨b, hb, rfl⟩
    have hreg : b ∈ regDomain f (A : Set S) := by
      have := hx
      simp only [pbDomain, mem_preimage, Homeomorph.symm_apply_apply] at this
      exact this
    exact not_mem_regDomain hfwd hb hreg

/-- **`DescentHyp` for every non-exceptional type**, with no further hypothesis.
- If some `q ∉ W_reg ∪ A` exists, use the comparison surfaces (`descentHyp_of_spare`).
- Otherwise `W_reg = S ∖ A`. Then every frontier point of `ψ(W_reg)` is a marked point with a
  punctured neighbourhood inside `ψ(W_reg)`, and descent uses the punctured isotopy extension. -/
theorem descentHyp_of_nonexceptional {A : Finset S} {g : ℕ} (hg : HasGenus S g)
    (hex : ¬ IsExceptionalType g A.card 0) {f : LocalMap S}
    (hfwd : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A) :
    DescentHyp (A : Set S) f := by
  classical
  by_cases hsp : ∃ q, q ∉ regDomain f (A : Set S) ∧ q ∉ A
  · exact descentHyp_of_spare hg hex hfwd hsp
  · push_neg at hsp
    intro m m' _
    haveI : T2Space m'.carrier := m'.marking.t2Space
    refine ⟨m.exists_isHoloDiscCover_image hg hex A rfl, Or.inr fun p _ => ?_⟩
    have hsub : (m'.marking '' (A : Set S))ᶜ ⊆ pbDomain f (A : Set S) m' := by
      intro y hy
      show m'.marking.symm y ∈ regDomain f (A : Set S)
      by_contra hreg
      exact hy ⟨m'.marking.symm y, hsp _ hreg, m'.marking.apply_symm_apply y⟩
    filter_upwards [MS.eventually_compl_of_finite (A.finite_toSet.image m'.marking) p] with y hy
    exact hsub hy

/-- **The standing hypotheses with hyperbolicity discharged.** `PullbackHyp` from the elementary
hypotheses on `f` and the non-exceptional type `2g − 2 + |A| > 0`. -/
theorem PullbackHyp.of_nonexceptional {A : Finset S} {g : ℕ} (hg : HasGenus S g)
    (hex : ¬ IsExceptionalType g A.card 0) {f : LocalMap S} (hf : Continuous f.map)
    (hopen : IsOpenMap f.map) (hsing : f.singularValues ⊆ (A : Set S))
    (hfwd : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    (hqc : ∃ K, 1 ≤ K ∧ IsLocallyKQCOn K f.totalize (regDomain f (A : Set S)))
    (hiso : ∀ x ∈ (f.source : Set S), f.totalize x ∈ (A : Set S) →
      ∀ᶠ y in nhdsWithin x {x}ᶜ, y ∈ regDomain f (A : Set S)) :
    PullbackHyp (A : Set S) f where
  finite := A.finite_toSet
  continuous := hf
  isOpenMap := hopen
  singularValues := hsing
  forward := hfwd
  qc := hqc
  isolated := hiso
  descent := descentHyp_of_nonexceptional hg hex hfwd

end Thurston

end
