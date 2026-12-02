module

public import Thurston.Topology.SphereAxisPacking
public import Thurston.Topology.PositiveCurveModulus
public import Thurston.Topology.DisjointClosedNeighborhoods

@[expose] public section

/-! # Disjoint conformal collars for a finite multicurve -/

open Set Function Metric Topology LiZhongQC
noncomputable section

namespace Thurston

/-- Take disjoint open neighbourhoods of the compact projected axes, and
use the local annulus chart on each one. -/
theorem exists_disjoint_confAnnuli_of_pairwise_int_eq_zero
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X] [CompactSpace X]
    {A : Finset X} {p : ℂ → X} (hp : MS.IsHoloDiscCover (A : Set X) p)
    {I : Type*} [Finite I] (c : I → CurveRep A)
    (hc : Injective (fun i => (Quotient.mk _ (c i) : SimpleClass A)))
    (hzero : Pairwise fun i j => loopInt (c i).loop (c j).loop = 0) :
    ∃ B : I → ConfAnnulus X,
      (∀ i, (B i).r₂ ≤ 1) ∧
      (Pairwise fun i j => Disjoint ((B i).e '' (B i).dom) ((B j).e '' (B j).dom)) ∧
      ∀ i, ∃ hP : ∀ z ∈ (B i).dom, (B i).e z ∈ puncturedOpens A,
        ((B i).toOpens (puncturedOpens A) hP).HasCore (c i).loop := by
  let a (i : I) : SimpleClass A := Quotient.mk _ (c i)
  have hI (i j : I) (hij : i ≠ j) : (a i).int (a j) = 0 := hzero hij
  obtain ⟨d, L, -, hDisj, hRange⟩ := exists_disjoint_representatives_with_axes hp a hc hI
  let F (i : I) : Set X := Subtype.val '' range (d i).loop
  have hF (i : I) : IsClosed (F i) :=
    ((isCompact_range (d i).loop.continuous).image continuous_subtype_val).isClosed
  have hFDisj (i j : I) (hij : i ≠ j) : Disjoint (F i) (F j) := by
    apply Set.disjoint_left.2
    rintro x ⟨z, hz, rfl⟩ ⟨w, hw, he⟩
    have hwz : w = z := Subtype.ext he
    exact Set.disjoint_left.1 (hDisj i j hij) hz (hwz ▸ hw)
  obtain ⟨U, hOpen, hSub, hU⟩ := exists_disjoint_open_neighborhoods F hF hFDisj
  have hCollar (i : I) :
      ∃ B : ConfAnnulus X, B.r₂ ≤ 1 ∧ B.e '' B.dom ⊆ U i ∧
        ∃ hP : ∀ z ∈ B.dom, B.e z ∈ puncturedOpens A,
          (B.toOpens (puncturedOpens A) hP).HasCore (c i).loop := by
    have hAxis := hSub i
    change Subtype.val '' range (d i).loop ⊆ U i at hAxis
    rw [hRange] at hAxis
    obtain ⟨B, hR, hB, hP, hCore⟩ :=
      (L i).exists_confAnnulus_inside_of_axis_subset hp (a i).out.simple (hOpen i) hAxis
    refine ⟨B, hR, hB, hP, ?_⟩
    have hHom : UnorientedHomotopic (a i).out.loop (c i).loop :=
      Quotient.exact (Quotient.out_eq (a i))
    rcases hHom with h | h
    · exact ((B.toOpens (puncturedOpens A) hP).hasCore_congr h).1 hCore
    · exact ((B.toOpens (puncturedOpens A) hP).hasCore_reverseLoop).1
        (((B.toOpens (puncturedOpens A) hP).hasCore_congr h).1 hCore)
  choose B hR hBU hCore using hCollar
  exact ⟨B, hR, fun i j hij => (hU hij).mono (hBU i) (hBU j), hCore⟩

end Thurston

