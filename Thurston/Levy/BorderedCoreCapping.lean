module

public import Thurston.Levy.OutwardCapDiscs
public import Thurston.Levy.ClosedOutwardCaps
public import Thurston.Levy.CapEnlargements
public import Thurston.Levy.CentredCapChart
public import Thurston.Levy.CapExteriorNeighbourhood
public import Thurston.Levy.PuncturedCapChart
public import Thurston.Levy.FiniteCapFamily

@[expose] public section

/-! # Capping a collared bordered core inside the marked surface -/

open Set Filter Function Metric Topology LiZhongQC
noncomputable section

namespace Thurston

/-- A closed bordered core and its disjoint, collared boundary circles
in the complement of the marked points. -/
structure CollaredBorderedCore {I X : Type*} [TopologicalSpace X] [T2Space X]
    (A : Finset X) (K : Set X) where
  closed : IsClosed K
  pathConnected : IsPathConnected (interior K)
  closure_interior : K ⊆ closure (interior K)
  avoids_marks : K ⊆ (A : Set X)ᶜ
  boundary : I → C(Circle, puncturedOpens A)
  simple i : IsSimpleLoop (boundary i)
  frontier_eq : frontier K = ⋃ i, range (fun t => (boundary i t : X))
  disjoint_boundary : Pairwise fun i j =>
    Disjoint (range (fun t => (boundary i t : X))) (range (fun t => (boundary j t : X)))
  exterior i (x : X) : x ∈ range (fun t => (boundary i t : X)) →
    ∃ W ∈ 𝓝 x, IsPreconnected (W \ K)

/-- If the core is contained in no disc with at most one marked point,
and every boundary circle is trivial or peripheral, inclusion of the
open core into the surface punctured at the singular values is
surjective on fundamental groups. Each outward cap adds no generator. -/
theorem surjective_fundamentalGroup_of_inessential_core_boundary
    {I X : Type*} [Finite I] [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [PreconnectedSpace X]
    {A : Finset X} {K P : Set X} (core : CollaredBorderedCore (I := I) A K)
    (hP : P ⊆ (A : Set X))
    (hNoSmallDisc : ∀ e : ℂ → X, IsLocalHomeomorph e → InjOn e (closedBall 0 1) →
      ∀ marks : Finset X, marks.card ≤ 1 → e '' closedBall 0 1 ∩ (A : Set X) ⊆ (marks : Set X) →
      ¬ K ⊆ e '' closedBall 0 1)
    {π : ℂ → puncturedOpens A} (hπ : IsCoveringMap π) (hπS : Surjective π)
    (hremove : ∀ a ∈ A, ∃ p : ℂ → ((((A : Set X) \ {a})ᶜ) : Set X),
      IsCoveringMap p ∧ Surjective p)
    (hbad : ∀ i, ¬ IsEssentialLoop (core.boundary i) ∨ IsPeripheralLoop A (core.boundary i))
    (y : ↥((Subtype.val : (Pᶜ : Set X) → X) ⁻¹' interior K)) :
    Surjective (FundamentalGroup.map (ContinuousMap.subtypeVal _) y) := by
  classical
  have hB (i : I) : range (fun t => (core.boundary i t : X)) ⊆ frontier K := by
    rw [core.frontier_eq]
    exact subset_iUnion (fun j : I => range (fun t => (core.boundary j t : X))) i
  obtain ⟨e, marks, he, hout, hd⟩ := exists_pairwise_disjoint_outward_cap_discs K
    core.pathConnected.isConnected.isPreconnected core.closure_interior hNoSmallDisc A.finite_toSet
    hπ hπS hremove core.boundary core.simple hB core.closed core.disjoint_boundary hbad
  have hC (i : I) := he i
  choose hc hi hl hO hcircle hcard hmark using hC
  have hAv (i : I) : Disjoint (e i '' sphere (0 : ℂ) 1) (A : Set X) := by
    rw [hcircle i]
    exact Set.disjoint_left.2 fun x hx hA => by
      obtain ⟨t, rfl⟩ := hx
      exact (core.boundary i t).2 hA
  have hSmall (i : I) : ((e i '' closedBall (0 : ℂ) 1) ∩ (A : Set X)).Subsingleton :=
    fun x hx y hy => Finset.card_le_one.1 (hcard i) x (hmark i hx) y (hmark i hy)
  choose Φ hΦ hΦinj hΦo hΦc hΦs hΦmark using fun i =>
    exists_centred_cap_chart (hl i) (hi i) (hSmall i) (hAv i)
  let D (i : I) := Φ i '' ball (0 : ℂ) 1
  let C (i : I) := Φ i '' closedBall (0 : ℂ) 1
  have hDopen (i : I) : IsOpen (D i) := (hΦ i).isOpenMap _ isOpen_ball
  have hDout (i : I) : Disjoint (D i) K := by
    change Disjoint (Φ i '' ball (0 : ℂ) 1) K
    rw [hΦo i]
    exact hout i
  have hDdisj : Pairwise fun i j => Disjoint (D i) (D j) := by
    intro i j hij
    change Disjoint (Φ i '' ball (0 : ℂ) 1) (Φ j '' ball (0 : ℂ) 1)
    rw [hΦo i, hΦo j]
    exact hd hij
  have hCl (i : I) : closure (D i) = C i :=
    (closure_frontier_embedded_disc (hΦ i).continuous (hΦinj i) (hDopen i)).1
  have hF (i : I) : frontier (D i) = range (fun t => (core.boundary i t : X)) :=
    (closure_frontier_embedded_disc (hΦ i).continuous (hΦinj i) (hDopen i)).2.trans
      ((hΦs i).trans (hcircle i))
  have hFront : frontier K = ⋃ i, frontier (D i) :=
    core.frontier_eq.trans (congrArg iUnion (funext hF)).symm
  have hFK (i : I) : frontier (D i) ⊆ frontier K := by
    rw [hFront]
    exact subset_iUnion (fun j => frontier (D j)) i
  have hFK' (i : I) : frontier (D i) ⊆ K :=
    (hFK i).trans (frontier_subset_closure.trans core.closed.closure_eq.subset)
  have hFull : K ∪ ⋃ i, D i = univ := by
    apply union_outward_caps_eq_univ K D core.closed
      (core.pathConnected.nonempty.mono interior_subset) hDopen hFK'
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hFront ▸ hx)
    have hh := union_outward_cap_mem_nhds_of_preconnected_exterior (hDopen i) (hDout i) (hFK' i) hi
      (core.exterior i x (hF i ▸ hi))
    exact mem_of_superset hh (union_subset_union_right K (subset_iUnion _ i))
  have hCover : interior K ∪ ⋃ i, C i = univ := by
    rw [← show (fun i => closure (D i)) = C from funext hCl]
    exact interior_union_closed_outward_caps_eq_univ core.closed hFull hFront.subset
  have hCdisj : Pairwise fun i j => Disjoint (C i) (C j) := by
    intro i j hij
    rw [← hCl i, ← hCl j]
    apply pairwise_disjoint_closed_outward_caps hDout hFK' hDdisj _ hij
    intro i j hij
    rw [hF i, hF j]
    exact core.disjoint_boundary hij
  have hCoreDisj (i : I) : Disjoint (interior K) (C i) := by
    rw [← hCl i]
    exact disjoint_interior_closed_outward_cap (hDout i) (hFK i)
  obtain ⟨r, hR⟩ := exists_avoiding_cap_enlargements A.finite_toSet Φ hΦ hΦinj hCdisj
  let U (i : I) := Φ i '' ball (0 : ℂ) (r i)
  let K' : Set (Pᶜ : Set X) := Subtype.val ⁻¹' interior K
  let V (i : I) : Set (Pᶜ : Set X) := Subtype.val ⁻¹' U i
  have hAvoid (i j : I) (h : j ≠ i) : Disjoint (U i) (C j) := (hR i).2.2.1 j h
  have hAttach (i : I) : IsOpen (V i) ∧ IsPathConnected (V i) ∧ IsPathConnected (K' ∩ V i) ∧
      ∃ x : ↥(K' ∩ V i), Surjective (FundamentalGroup.map
        (ContinuousMap.inclusion (inter_subset_right : K' ∩ V i ⊆ V i)) x) := by
    have hSingle : U i ∩ P ⊆ {Φ i 0} := fun x hx =>
      hΦmark i ⟨(hR i).2.2.2 ⟨hx.1, hP hx.2⟩, hP hx.2⟩
    have hOverlap := enlarged_cap_inter_core_eq_image_annular_band (interior K) Φ i
      (hR i).1 (hR i).2.1 hCover (hCoreDisj i) (hAvoid i)
    exact punctured_cap_chart_attachment (hR i).1 (hΦ i) (hR i).2.1 hSingle hOverlap
  have hKsub : interior K ⊆ Pᶜ :=
    interior_subset.trans (core.avoids_marks.trans (compl_subset_compl.2 hP))
  let E : (interior K : Set X) ≃ₜ K' :=
    { toFun := fun x => ⟨⟨x, hKsub x.2⟩, x.2⟩
      invFun := fun x => ⟨x.1.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  letI : PathConnectedSpace (interior K : Set X) := isPathConnected_iff_pathConnectedSpace.1 core.pathConnected
  have hK' : IsPathConnected K' := isPathConnected_iff_pathConnectedSpace.2 E.pathConnectedSpace
  have hCover' : K' ∪ ⋃ i, V i = univ := by
    apply eq_univ_of_forall
    intro x
    have hx : (x : X) ∈ interior K ∪ ⋃ i, C i := hCover.symm ▸ mem_univ (x : X)
    rcases hx with hx | hx
    · exact Or.inl hx
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      exact Or.inr (mem_iUnion.2 ⟨i, image_mono (closedBall_subset_ball (hR i).1) hi⟩)
  exact surjective_fundamentalGroup_of_finite_cap_family K' V
    (isOpen_interior.preimage continuous_subtype_val) hK'
    (fun i => (hAttach i).1) (fun i => (hAttach i).2.1) (fun i => (hAttach i).2.2.1)
    (fun hij x hx => enlarged_caps_inter_subset_core hCover hAvoid hij hx)
    (fun i => (hAttach i).2.2.2) hCover' y

/-- The paper's covering contradiction forces an essential,
nonperipheral boundary when the bordered core has a finite cover
placed inside the connected infinite one-step cover. -/
theorem exists_essential_boundary_of_finite_cover_placement
    {I X Y E : Type*} [Finite I] [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [PreconnectedSpace X] [TopologicalSpace Y]
    [TopologicalSpace E] [PathConnectedSpace E]
    {A : Finset X} {K P : Set X} (core : CollaredBorderedCore (I := I) A K)
    (hP : P ⊆ (A : Set X))
    (hNoSmallDisc : ∀ e : ℂ → X, IsLocalHomeomorph e → InjOn e (closedBall 0 1) →
      ∀ marks : Finset X, marks.card ≤ 1 → e '' closedBall 0 1 ∩ (A : Set X) ⊆ (marks : Set X) →
      ¬ K ⊆ e '' closedBall 0 1)
    {π : ℂ → puncturedOpens A} (hπ : IsCoveringMap π) (hπS : Surjective π)
    (hremove : ∀ a ∈ A, ∃ p : ℂ → ((((A : Set X) \ {a})ᶜ) : Set X),
      IsCoveringMap p ∧ Surjective p)
    {p : Y → ↥((Subtype.val : (Pᶜ : Set X) → X) ⁻¹' interior K)}
    {q : E → (Pᶜ : Set X)} (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    (f : C(Y, E)) (hf : q ∘ f = Subtype.val ∘ p)
    (y : ↥((Subtype.val : (Pᶜ : Set X) → X) ⁻¹' interior K)) (e : p ⁻¹' {y})
    [Finite (p ⁻¹' {y})] [Infinite (q ⁻¹' {(y : (Pᶜ : Set X))})] :
    ∃ i, IsEssentialLoop (core.boundary i) ∧ ¬ IsPeripheralLoop A (core.boundary i) := by
  by_contra hn
  push Not at hn
  have hbad (i : I) : ¬ IsEssentialLoop (core.boundary i) ∨ IsPeripheralLoop A (core.boundary i) :=
    or_iff_not_imp_left.2 (by simpa using hn i)
  have hsurj := surjective_fundamentalGroup_of_inessential_core_boundary core hP hNoSmallDisc
    hπ hπS hremove hbad y
  let f₀ : C(↥((Subtype.val : (Pᶜ : Set X) → X) ⁻¹' interior K), (Pᶜ : Set X)) :=
    ContinuousMap.subtypeVal _
  have hxy : f₀ y = (y : (Pᶜ : Set X)) := rfl
  have hcontra := not_surjective_fundamentalGroup_of_finite_cover_placement hp hq
    (g := f) (f := f₀) (x := (y : (Pᶜ : Set X))) hf hxy e
  change ¬ Surjective (FundamentalGroup.mapOfEq f₀ (rfl : f₀ y = f₀ y)) at hcontra
  rw [FundamentalGroup.mapOfEq_rfl] at hcontra
  exact hcontra hsurj

end Thurston
