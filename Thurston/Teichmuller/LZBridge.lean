module

public import Thurston.Teichmuller.TeichDist
public import LiZhongQC.Lemmas.FiniteTypeTeichMetric
public import LiZhongQC.Lemmas.SchottkyClosedGenus
public import LiZhongQC.Lemmas.S32wSymmExtPunctured
public import LiZhongQC.Lemmas.UniformizedUniqueness

@[expose] public section

/-! # Bridge to Li–Zhong's finite-type Teichmüller space: the model translation

`docs/BRIDGE-PLAN.md`, step 2. Let `S` be a compact connected Riemann surface of genus `g` and `A`
a finite set of marks. A marked structure `(X, φ)` becomes Li–Zhong's marked surface of finite
type `(g, |A|, 0)`. Its base is the punctured surface `S₀ = S ∖ A`, its surface is
`X ∖ φ(A)`, and its marking is the restriction of `φ` (`MarkedStructure.toLZ`).

* `isKQuasiconformal_iff_isKQCRS`: Li–Zhong's `IsKQCRS` is definitionally our
  `IsKQuasiconformal`.
* `puncturedStructure`, `puncturedRS`: a closed Riemann surface minus a finite set, as a surface
  of finite type `(g, n, 0)`. There are no holes, and the inclusion is the embedding.
* `baseStructure`: the finite-type structure of the base `S₀ = S ∖ A`.
-/

universe u

open Set LiZhongQC
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

namespace LZBridge

/-- Li–Zhong's `K`-quasiconformality of homeomorphisms of Riemann surfaces is ours. -/
theorem isKQuasiconformal_iff_isKQCRS {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] (f : X ≃ₜ Y) (K : ℝ) :
    IsKQuasiconformal K f ↔ IsKQCRS f K := Iff.rfl

/-- A compact connected Riemann surface as a Li–Zhong closed Riemann surface. -/
def closedRS (X : Type u) [TopologicalSpace X] [T2Space X] [ConnectedSpace X] [CompactSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] : ClosedRS.{u} := ⟨X⟩

theorem mem_puncturedOpens_iff {X : Type u} [TopologicalSpace X] [T2Space X] (P : Finset X)
    (x : X) : x ∈ puncturedOpens P ↔ x ∉ P := by
  simp [puncturedOpens]

/-- A compact connected Riemann surface minus finitely many points is connected. -/
instance connectedSpace_puncturedOpens {X : Type u} [TopologicalSpace X] [T2Space X]
    [ConnectedSpace X] [CompactSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] (P : Finset X) :
    ConnectedSpace (puncturedOpens P) :=
  s31hy_connected_punctured (X := closedRS X) P

/-- **A closed surface minus `n` points is of finite type `(g, n, 0)`.** -/
def puncturedStructure (X : ClosedRS.{u}) (P : Finset X.carrier) {g n : ℕ}
    (hg : HasGenus X.carrier g) (hn : P.card = n) :
    FiniteTypeStructure (puncturedOpens P) g n 0 where
  X := X
  P := P
  D := fun j => j.elim0
  ι := Subtype.val
  genus := hg
  card_P := hn
  disc := fun j => j.elim0
  disjoint := fun i => i.elim0
  disjoint_P := fun j => j.elim0
  embedding := (puncturedOpens P).isOpen.isOpenEmbedding_subtypeVal
  holomorphic := (contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero
  range_ι := by
    ext x
    simp [puncturedOpens]

/-- The punctured surface as a Li–Zhong Riemann surface of finite type. -/
def puncturedRS (X : ClosedRS.{u}) (P : Finset X.carrier) {g n : ℕ} (hg : HasGenus X.carrier g)
    (hn : P.card = n) : FiniteTypeRS.{u} g n 0 where
  carrier := puncturedOpens P
  connectedSpace := s31hy_connected_punctured P
  structure' := puncturedStructure X P hg hn

end LZBridge

namespace MarkedStructure

open LZBridge

variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]

instance t2Space_carrier (m : MarkedStructure S) : T2Space m.carrier := m.marking.t2Space

instance compactSpace_carrier (m : MarkedStructure S) : CompactSpace m.carrier :=
  m.marking.compactSpace

instance connectedSpace_carrier (m : MarkedStructure S) : ConnectedSpace m.carrier :=
  m.marking.surjective.connectedSpace m.marking.continuous

/-- The carrier of a marked structure as a closed Riemann surface. -/
def closedRS (m : MarkedStructure S) : ClosedRS.{u} := LZBridge.closedRS m.carrier

/-- The marked points `φ(A)`. -/
def markImage (m : MarkedStructure S) (A : Finset S) : Finset m.carrier := by
  classical
  exact A.image m.marking

theorem card_markImage (m : MarkedStructure S) (A : Finset S) :
    (m.markImage A).card = A.card := by
  classical
  exact Finset.card_image_of_injective A m.marking.injective

theorem mem_markImage (m : MarkedStructure S) (A : Finset S) (x : S) :
    m.marking x ∈ m.markImage A ↔ x ∈ A := by
  classical
  exact m.marking.injective.mem_finset_image

/-- The restricted marking `S ∖ A → X ∖ φ(A)`. -/
def puncturedMarking (m : MarkedStructure S) (A : Finset S) :
    puncturedOpens A ≃ₜ puncturedOpens (m.markImage A) :=
  m.marking.subtype fun x => by
    rw [mem_puncturedOpens_iff, mem_puncturedOpens_iff, m.mem_markImage]

theorem puncturedMarking_apply (m : MarkedStructure S) (A : Finset S) (x : puncturedOpens A) :
    ((m.puncturedMarking A x : puncturedOpens (m.markImage A)) : m.carrier) = m.marking x := rfl

theorem isQCRS_puncturedMarking (m : MarkedStructure S) (A : Finset S) :
    IsQCRS (m.puncturedMarking A) := by
  obtain ⟨K, hK⟩ := m.isQuasiconformal
  exact ⟨K, s32w_isKQCRS_restrict_opens (e := m.marking) (fun y => rfl) hK⟩

/-- **The model translation**: `(X, φ) ↦ (X ∖ φ(A), φ|)`, a Li–Zhong marked surface of type
`(g, |A|, 0)` over the punctured base `S ∖ A`. -/
def toLZ (m : MarkedStructure S) (A : Finset S) {g : ℕ} (hg : HasGenus S g) :
    MarkedFiniteTypeRS (puncturedOpens A) g A.card 0 where
  X := puncturedRS m.closedRS (m.markImage A) (hasGenus_of_homeomorph hg m.marking)
    (m.card_markImage A)
  marking := m.puncturedMarking A
  qc := m.isQCRS_puncturedMarking A

/-- The inclusion of the Li–Zhong surface `X ∖ φ(A)` into `X`. -/
def toLZVal (m : MarkedStructure S) (A : Finset S) {g : ℕ} (hg : HasGenus S g)
    (y : (m.toLZ A hg).X.carrier) : m.carrier :=
  @Subtype.val m.carrier (fun x => x ∈ puncturedOpens (m.markImage A)) y

theorem toLZVal_marking (m : MarkedStructure S) (A : Finset S) {g : ℕ} (hg : HasGenus S g)
    (x : puncturedOpens A) : m.toLZVal A hg ((m.toLZ A hg).marking x) = m.marking x := rfl

theorem toLZVal_not_mem (m : MarkedStructure S) (A : Finset S) {g : ℕ} (hg : HasGenus S g)
    (y : (m.toLZ A hg).X.carrier) : m.toLZVal A hg y ∉ m.markImage A :=
  (mem_puncturedOpens_iff _ _).1
    (@Subtype.property m.carrier (fun x => x ∈ puncturedOpens (m.markImage A)) y)

end MarkedStructure

namespace LZBridge

variable (S : Type u) [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]

/-- The finite-type structure of the base `S ∖ A`. -/
def baseStructure (A : Finset S) {g : ℕ} (hg : HasGenus S g) :
    FiniteTypeStructure (puncturedOpens A) g A.card 0 :=
  puncturedStructure (closedRS S) A hg rfl

end LZBridge

/-! ### Restriction: our comparisons give Li–Zhong comparisons -/

namespace MarkedStructure

open LZBridge

variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]

/-- **Restriction of a comparison.** A `K`-comparison of marked structures relative to `A`
restricts to a Li–Zhong comparison of the punctured surfaces: `K`-quasiconformal, with
`c ∘ φ₁` homotopic to `φ₂` on `S ∖ A`. -/
theorem exists_lzComparison_of {A : Finset S} {g : ℕ} (hg : HasGenus S g) {K : ℝ}
    {m₁ m₂ : MarkedStructure S} (c : m₁.carrier ≃ₜ m₂.carrier) (hc : IsKQuasiconformal K c)
    (hiso : IsotopicToIdRel (A : Set S) ((m₁.marking.trans c).trans m₂.marking.symm)) :
    ∃ c' : (m₁.toLZ A hg).X.carrier ≃ₜ (m₂.toLZ A hg).X.carrier, IsKQCRS c' K ∧
      ContinuousMap.Homotopic
        (((m₁.toLZ A hg).marking.trans c' : puncturedOpens A ≃ₜ (m₂.toLZ A hg).X.carrier) :
          C(puncturedOpens A, (m₂.toLZ A hg).X.carrier))
        ((m₂.toLZ A hg).marking : C(puncturedOpens A, (m₂.toLZ A hg).X.carrier)) ∧
      ∀ y, m₂.toLZVal A hg (c' y) = c (m₁.toLZVal A hg y) := by
  obtain ⟨Φ, hΦA, hΦ⟩ := hiso
  set H : S ≃ₜ S := (m₁.marking.trans c).trans m₂.marking.symm with hHdef
  -- `c (φ₁ x) = φ₂ (H x)`
  have hcH : ∀ x, c (m₁.marking x) = m₂.marking (H x) := fun x => by
    simp [hHdef]
  have hHA : ∀ a ∈ (A : Set S), H a = a := fun a ha => by
    rw [← hΦ a, Φ.final_apply]
    exact hΦA 1 a ha
  have hHmem : ∀ x, x ∈ A ↔ H x ∈ A := fun x => by
    constructor
    · intro hx; rw [hHA x hx]; exact hx
    · intro hx
      have h1 : H (H x) = H x := hHA _ hx
      rw [← H.injective h1]; exact hx
  -- the restriction of `c`
  have hiff : ∀ y : m₁.carrier, y ∈ puncturedOpens (m₁.markImage A) ↔
      c y ∈ puncturedOpens (m₂.markImage A) := fun y => by
    obtain ⟨x, rfl⟩ := m₁.marking.surjective y
    rw [mem_puncturedOpens_iff, mem_puncturedOpens_iff, m₁.mem_markImage, hcH,
      m₂.mem_markImage, hHmem]
  set c' : (m₁.toLZ A hg).X.carrier ≃ₜ (m₂.toLZ A hg).X.carrier := c.subtype hiff with hc'
  have hc'K : IsKQCRS c' K := s32w_isKQCRS_restrict_opens (e := c) (fun y => rfl) hc
  refine ⟨c', hc'K, ⟨ContinuousMap.Homotopy.symm ?_⟩, fun y => rfl⟩
  -- the homotopy `t ↦ φ₂ ∘ Φ_t` on `S ∖ A`
  refine
    { toFun := fun p => ⟨m₂.marking (Φ.toContinuousMap (p.1, (p.2 : S))), ?_⟩
      continuous_toFun := ?_
      map_zero_left := ?_
      map_one_left := ?_ }
  · show m₂.marking (Φ.toContinuousMap (p.1, (p.2 : S))) ∈
      puncturedOpens (X := m₂.carrier) (m₂.markImage A)
    rw [mem_puncturedOpens_iff, m₂.mem_markImage]
    exact apply_not_mem_of_fixes hΦA p.1 ((mem_puncturedOpens_iff _ _).1 p.2.2)
  · exact ((m₂.marking.continuous.comp (Φ.toContinuousMap.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))))).subtype_mk _
  · intro x
    apply Subtype.ext
    show m₂.marking (Φ.toContinuousMap (0, (x : S))) = m₂.marking x
    rw [Φ.map_zero_left]
  · intro x
    apply Subtype.ext
    show m₂.marking (Φ.toContinuousMap (1, (x : S))) = c (m₁.marking x)
    rw [← Φ.final_apply, hΦ, hcH]

/-- **Restriction of a comparison** (existential form). -/
theorem exists_lzComparison {A : Finset S} {g : ℕ} (hg : HasGenus S g) {K : ℝ}
    {m₁ m₂ : MarkedStructure S} (h : KComparable (A : Set S) K m₁ m₂) :
    ∃ c' : (m₁.toLZ A hg).X.carrier ≃ₜ (m₂.toLZ A hg).X.carrier, IsKQCRS c' K ∧
      ContinuousMap.Homotopic
        (((m₁.toLZ A hg).marking.trans c' : puncturedOpens A ≃ₜ (m₂.toLZ A hg).X.carrier) :
          C(puncturedOpens A, (m₂.toLZ A hg).X.carrier))
        ((m₂.toLZ A hg).marking : C(puncturedOpens A, (m₂.toLZ A hg).X.carrier)) := by
  obtain ⟨c, hc, hiso⟩ := h
  obtain ⟨c', h1, h2, -⟩ := exists_lzComparison_of hg c hc hiso
  exact ⟨c', h1, h2⟩

/-- **Distances: Li–Zhong's is at most ours.** -/
theorem teichDistanceFT_le_of_kComparable {A : Finset S} {g : ℕ} (hg : HasGenus S g) {K : ℝ}
    {m₁ m₂ : MarkedStructure S} (h : KComparable (A : Set S) K m₁ m₂) :
    teichDistanceFT (Quot.mk _ (m₁.toLZ A hg)) (Quot.mk _ (m₂.toLZ A hg)) ≤ Real.log K / 2 := by
  obtain ⟨c', hc'K, hhom⟩ := exists_lzComparison hg h
  have hK1 : 1 ≤ K := hc'K.1
  have hmem : (1 / 2) * Real.log (maxDilatationRS c').toReal ∈
      ft_teichSet (Quot.mk _ (m₁.toLZ A hg)) (Quot.mk _ (m₂.toLZ A hg)) :=
    ⟨_, _, c', rfl, rfl, ⟨K, hc'K⟩, hhom, rfl⟩
  have hle : teichDistanceFT (Quot.mk _ (m₁.toLZ A hg)) (Quot.mk _ (m₂.toLZ A hg)) ≤
      (1 / 2) * Real.log (maxDilatationRS c').toReal :=
    csInf_le ⟨0, ft_teichSet_nonneg _ _⟩ hmem
  haveI : Nonempty (m₁.toLZ A hg).X.carrier :=
    @ConnectedSpace.toNonempty _ _ (m₁.toLZ A hg).X.connectedSpace
  have h1 : 1 ≤ (maxDilatationRS c').toReal := s29_m_one_le_toReal ⟨K, hc'K⟩
  have h2 : (maxDilatationRS c').toReal ≤ K := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (maxDilatationRS_le hc'K)
    rwa [ENNReal.toReal_ofReal (by linarith)] at this
  have h3 := Real.log_le_log (by linarith) h2
  linarith

/-- **Equivalence transfers to Li–Zhong's model.** -/
theorem Equiv.toLZ {A : Finset S} {g : ℕ} (hg : HasGenus S g) {m₁ m₂ : MarkedStructure S}
    (h : Equiv (A : Set S) m₁ m₂) : MarkedFiniteTypeRS.Equiv (m₁.toLZ A hg) (m₂.toLZ A hg) := by
  obtain ⟨c', hc'K, hhom⟩ := exists_lzComparison hg h.kComparable_one
  exact ⟨c', (isKQCRS_one_iff c').1 hc'K, hhom⟩

end MarkedStructure

end Thurston

end
