module

public import Thurston.Cylinder.CloseLoops
public import Thurston.Obstruction.GeometricMatrixFinite
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

@[expose] public section

/-! # Countably many marked simple classes -/

open Set Function Filter Topology LiZhongQC
open scoped Manifold ContDiff

namespace Thurston

/-- When the simple classes have annular representatives, their marked
homotopy classes form a countable set. Each annular core has an open
neighbourhood of loops in the same class. -/
theorem countable_simpleClass_of_positive_modulus
    {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S] [SecondCountableTopology S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S}
    (hpos : ∀ β : CurveRep A, curveMod β.loop ≠ 0) : Countable (SimpleClass A) := by
  classical
  choose B hB using fun c : SimpleClass A => exists_annulus_of_curveMod_ne_zero (hpos c.out)
  let O (c : SimpleClass A) := interior (loopClass (B c).core)
  have hOpen (c : SimpleClass A) : IsOpen (O c) := isOpen_interior
  have hNonempty (c : SimpleClass A) : (O c).Nonempty := by
    refine ⟨(B c).core, mem_interior_iff_mem_nhds.2 ?_⟩
    have hdom : ∀ z, (B c).core z ∈ (B c).e '' annulus (B c).r₁ (B c).r₂ := fun z =>
      ⟨_, (B c).mem_dom_of_norm (B c).coreRadius_mem z, rfl⟩
    exact ((B c).eventually_homotopic hdom).mono fun _ h => Or.inl h.2
  have hdisj : Pairwise (Disjoint on O) := by
    intro c d hcd
    change Disjoint (O c) (O d)
    rw [disjoint_left]
    intro γ hc hd
    have hc' : UnorientedHomotopic γ (B c).core := interior_subset hc
    have hd' : UnorientedHomotopic γ (B d).core := interior_subset hd
    have hcB : UnorientedHomotopic (B c).core c.out.loop := hB c
    have hdB : UnorientedHomotopic (B d).core d.out.loop := hB d
    have h : UnorientedHomotopic c.out.loop d.out.loop :=
      (hc'.trans hcB).symm.trans (hd'.trans hdB)
    apply hcd
    exact (Quotient.out_eq c).symm.trans ((Quotient.sound h).trans (Quotient.out_eq d))
  exact hdisj.countable_of_isOpen_disjoint hOpen hNonempty

end Thurston
