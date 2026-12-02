module

public import Thurston.Teichmuller.LZProper

@[expose] public section

/-! # Compact marked representatives with the exact Teichmüller marking -/

open Set Topology LiZhongQC
open scoped Manifold ContDiff

noncomputable section
namespace Thurston

open LZBridge MarkedStructure
universe u

variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S} {g : ℕ}

/-- A quasiconformal marking homotopic to the given finite-type
marking can be used as the pointwise restriction of a compact marking
representing the same Teichmüller point. -/
theorem exists_exact_compact_marked_representative_of_homotopic_marking
    (hg : HasGenus S g) (hex : ¬ IsExceptionalType g A.card 0)
    (x : TeichM S A hg hex)
    (B : MarkedFiniteTypeRS (puncturedOpens A) g A.card 0)
    (hB : Quot.mk _ B = toLZTeich hg x)
    (T : puncturedOpens A ≃ₜ B.X.carrier) (hQC : IsQCRS T)
    (hT : (B.marking : C(puncturedOpens A, B.X.carrier)).Homotopic T) :
    ∃ (m : MarkedStructure S) (e : B.X.carrier ≃ₜ puncturedOpens (m.markImage A)),
      (Quotient.mk (MarkedStructure.setoid S (A : Set S)) m : TeichM S A hg hex) = x ∧
      IsBiholomorphic e ∧ ∀ s : puncturedOpens A, e (T s) = m.puncturedMarking A s := by
  let B' : MarkedFiniteTypeRS (puncturedOpens A) g A.card 0 := ⟨B.X, T, hQC⟩
  have hE : MarkedFiniteTypeRS.Equiv B' B := by
    refine ⟨Homeomorph.refl _, ⟨mdifferentiable_id, id, mdifferentiable_id, fun _ => rfl, fun _ => rfl⟩, ?_⟩
    exact hT.symm
  obtain ⟨m, hm, ι, hι, hI, he⟩ := exists_toLZ_equiv_marking hg B'
  have hrepr : (Quotient.mk (MarkedStructure.setoid S (A : Set S)) m : TeichM S A hg hex) = x := by
    let y : TeichM S A hg hex := Quotient.mk (MarkedStructure.setoid S (A : Set S)) m
    suffices hy : y = x from hy
    apply Teich.eq_of_dist_eq_zero hg hex
    have hD := Teich.dist_eq_teichDistanceFT hg hex y x
    have hL : toLZTeich hg y = toLZTeich hg x :=
      (toLZTeich_mk hg m).trans ((Quot.sound hm).trans ((Quot.sound hE).trans hB))
    exact hD.trans ((congrArg (fun z => teichDistanceFT z (toLZTeich hg x)) hL).trans
      (ft_teichDistanceFT_self _))
  have he' (s : puncturedOpens A) : ι (T s) = m.marking s := he s
  have hrange : range ι = (↑(m.markImage A) : Set m.carrier)ᶜ := by
    ext p
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨s, rfl⟩ := T.surjective y
      rw [he' s]
      exact (m.puncturedMarking A s).2
    · intro hp
      let s := (m.puncturedMarking A).symm ⟨p, hp⟩
      refine ⟨T s, (he' s).trans ?_⟩
      exact congrArg Subtype.val ((m.puncturedMarking A).apply_symm_apply ⟨p, hp⟩)
  obtain ⟨e, heB, heι⟩ := exists_biholomorphic_punctured (X := m.closedRS) (m.markImage A) ι hι hI hrange
  refine ⟨m, e, hrepr, heB, fun s => Subtype.ext ?_⟩
  exact (heι (T s)).trans (he' s)

end Thurston
