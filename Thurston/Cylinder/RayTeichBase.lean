module

public import Thurston.Cylinder.RayTeich

@[expose] public section

/-! # The ray lower bound with hypotheses only on the base surface (Stage 5)

`exists_marked_tsum_le` asks for a disc cover of `X_t ∖ φ(A)` and for the pushed loop `φ ∘ β` to
be essential and nonperipheral. All three follow from the base surface.

* `isEssentialLoop_comp_homeomorph`: homeomorphisms preserve essential loops.
* `not_isPeripheralLoop_puncturedMarking`: the marking preserves nonperipheral loops.
* `exists_isHoloDiscCover_marked`: `X_t ∖ φ(A)` has a disc cover when the type is non-exceptional.
* `exists_marked_tsum_le_base`: the ray lower bound for a Li–Zhong Teichmüller deformation. Its
  hypotheses concern only `S ∖ A`, `β` and the cylinders of `q`.
-/

universe u

open Set Filter Topology TopologicalSpace LiZhongQC
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

/-- Homeomorphisms preserve essential loops. -/
theorem isEssentialLoop_comp_homeomorph {Y Y' : Type*} [TopologicalSpace Y] [TopologicalSpace Y']
    (h : Y ≃ₜ Y') {γ : C(Circle, Y)} (hγ : IsEssentialLoop γ) :
    IsEssentialLoop ((h : C(Y, Y')).comp γ) := by
  intro y' hhom
  apply hγ (h.symm y')
  have := (ContinuousMap.Homotopic.refl (h.symm : C(Y', Y))).comp hhom
  convert this using 1
  · ext t; simp
  · ext t; simp

variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S} {g : ℕ}

/-- The marking preserves nonperipheral loops. -/
theorem not_isPeripheralLoop_puncturedMarking (m : MarkedStructure S) {β : C(Circle, puncturedOpens A)}
    (hnp : ¬ IsPeripheralLoop A β) :
    ¬ IsPeripheralLoop (m.markImage A)
      ((m.puncturedMarking A : C(puncturedOpens A, puncturedOpens (m.markImage A))).comp β) := by
  classical
  rintro ⟨a', ha', h⟩
  obtain ⟨a, ha, rfl⟩ : ∃ a ∈ A, m.marking a = a' := by
    simpa [MarkedStructure.markImage] using ha'
  refine hnp ⟨a, ha, fun U hU => ?_⟩
  have hV : m.marking '' U ∈ 𝓝 (m.marking a) := by
    rw [← m.marking.map_nhds_eq]; exact image_mem_map hU
  obtain ⟨γ', hγ', hin⟩ := h _ hV
  set P := m.puncturedMarking A
  refine ⟨(P.symm : C(puncturedOpens (m.markImage A), puncturedOpens A)).comp γ', ?_, ?_⟩
  · have := (ContinuousMap.Homotopic.refl (P.symm : C(_, puncturedOpens A))).comp hγ'
    convert this using 1
    ext t; simp
  · intro t
    obtain ⟨u, hu, hut⟩ := hin t
    have hPs : m.marking ((P.symm (γ' t) : puncturedOpens A) : S) = (γ' t : m.carrier) :=
      congrArg Subtype.val (P.apply_symm_apply (γ' t))
    have : ((P.symm (γ' t) : puncturedOpens A) : S) = u :=
      m.marking.injective (hPs.trans hut.symm)
    show ((P.symm (γ' t) : puncturedOpens A) : S) ∈ U
    rw [this]; exact hu

/-- `X ∖ φ(A)` has a disc cover (non-exceptional type). -/
theorem exists_isHoloDiscCover_marked (m : MarkedStructure S) (hg : HasGenus S g)
    (hex : ¬ IsExceptionalType g A.card 0) :
    ∃ π : ℂ → m.carrier, MS.IsHoloDiscCover (m.markImage A : Set m.carrier) π :=
  exists_isHoloDiscCover_punctured (X := m.closedRS) (m.markImage A)
    (hasGenus_of_homeomorph hg m.marking) (m.card_markImage A) hex

/-- **Ray lower bound in `prop:cylinder-asymptotic`**, with hypotheses only on the base. -/
theorem exists_marked_tsum_le_base (hg : HasGenus S g) (hex : ¬ IsExceptionalType g A.card 0)
    (B : MarkedFiniteTypeRS (puncturedOpens A) g A.card 0) {q : puncturedOpens A → ℂ → ℂ}
    {q' : B.X.carrier → ℂ → ℂ} {k t : ℝ} (hT : IsTeichmullerMap B.marking q q' k)
    (hK : (1 + k) / (1 - k) = Real.exp (2 * t)) :
    ∃ m : MarkedStructure S, MarkedFiniteTypeRS.Equiv (m.toLZ A hg) B ∧
      ∀ {ι : Type*} (w ℓ : ι → ℝ) (F : ι → ℂ → puncturedOpens A) (hw : ∀ i, 0 < w i)
        (hℓ : ∀ i, 0 < ℓ i) (hcyl : ∀ i, IsVerticalCylinderChart q (F i) (w i))
        (hper : ∀ i, ∀ ζ ∈ flatStrip (w i), F i (ζ + ℓ i) = F i ζ)
        (hinj : ∀ i, ∀ ζ ∈ flatStrip (w i), ∀ ζ' ∈ flatStrip (w i), F i ζ = F i ζ' →
          ∃ n : ℤ, ζ' = ζ + n * ℓ i)
        (_hdisj : Pairwise fun i j => Disjoint (F i '' flatStrip (w i)) (F j '' flatStrip (w j)))
        (β : C(Circle, puncturedOpens A))
        (_hcore : ∀ i, (ConfAnnulus.ofPeriodic (hw i) (hℓ i)
          (fun _ hζ => (hcyl i).mdifferentiableAt hζ) (hper i) (hinj i)).HasCore β)
        (_hess : IsEssentialLoop β) (_hnp : ¬ IsPeripheralLoop A β),
        ∑' i, ENNReal.ofReal (w i / ℓ i) ≤
          ENNReal.ofReal (Real.exp (-(2 * t))) * markedMod A m β := by
  obtain ⟨m, hm, hbound⟩ := exists_marked_tsum_le hg B hT hK
  refine ⟨m, hm, fun w ℓ F hw hℓ hcyl hper hinj hdisj β hcore hess hnp => ?_⟩
  obtain ⟨π, hπ⟩ := exists_isHoloDiscCover_marked m hg hex
  exact hbound w ℓ F hw hℓ hcyl hper hinj hdisj β hcore hπ
    (isEssentialLoop_comp_homeomorph (m.puncturedMarking A) hess)
    (not_isPeripheralLoop_puncturedMarking m hnp)

end Thurston
