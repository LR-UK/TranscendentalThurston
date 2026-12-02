module

public import Thurston.Levy.PlacedEndCircle
public import Thurston.Levy.StableCoverCapSystem
public import Thurston.Levy.MarkedOriginalCapCoordinates
public import Thurston.Levy.ActualTerminalCap
public import Thurston.Teichmuller.MarkedPlaneCovers

@[expose] public section

/-! # The essential cap at the last target of the actual regular tower -/

open Set Filter Function Metric Topology LiZhongQC TauCeti TauCeti.UniversalCover SurfaceDynamics
open scoped ContDiff Manifold ENNReal Classical
noncomputable section
namespace Thurston

universe u

/-- The upper placed core and the ambient pushforward on its target
select an actual essential cap of bounded order. -/
theorem exists_essential_cap_in_marked_placed_target
    {S B U : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
    [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    [TopologicalSpace B] [PathConnectedSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ω B]
    [TopologicalSpace U]
    {f : LocalMap S} {A : Finset S} {g : ℕ} (hg : HasGenus S g)
    (hex : ¬ IsExceptionalType g A.card 0) (hthree : ¬ (g = 0 ∧ A.card = 3))
    (h : PullbackHyp (A : Set S) f)
    (hIslands : ∀ x₀ ∈ (f.source : Set S), ∀ y ∉ (A : Set S),
      {x | x ∈ connectedComponentIn (f.source : Set S) x₀ ∧ f.totalize x = y}.Infinite)
    (M : ℕ → MarkedStructure S) (j : ℕ)
    (hIndex : HasBorderedQuadraticIndex (M j).carrier)
    (D : PuncturedEndAtlas B)
    (t r : D.Index → ℝ) (ht : ∀ i, 0 < t i) (htr : ∀ i, t i < r i)
    (hr : ∀ i, r i < 1) :
    let A' := (M j).markImage A
    let P := puncturedOpens A'
    let K := puncturedEndCut D r
    let L := puncturedEndCut D t
    let f' (i : D.Index) : ℂ → B := (puncturedEndChart D.cap D.embedding i).symm
    let Y := puncturedCompositeOpen (A := A) h.continuous M j
    let Y' := puncturedCompositeOpen (A := A) h.continuous M (j + 1)
    let e : C(Y, P) := ContinuousMap.subtypeVal _
    let T := markedPuncturedIterateBetween h.continuous h.singularValues h.forward M (Nat.le_succ j)
    letI : Finite D.Index := D.index_finite
    letI := Fintype.ofFinite D.Index
    letI : T2Space (PunctureFilling D.cap) := D.hausdorff_filling
    ∀ (F : C(L, Y)) (hinj : Injective F)
      (p : U → B) (hp : IsCoveringMap p) (hFin : ∀ y, (p ⁻¹' {y}).Finite)
      (L' : Set U) (hc : IsPathConnected L') (hSub : p ⁻¹' interior K ⊆ L')
      (G : C(L', Y')) (hpL : MapsTo p L' L)
      (hComp : ∀ x : L', T (G x) = F ⟨p x, hpL x.2⟩)
      (W : D.Index → Set ℂ) (hW : ∀ i, IsOpen (W i))
      (hWd : ∀ i, W i ⊆ unitDiscPuncturedOpen)
      (hS : ∀ i, sphere (0 : ℂ) (r i) ⊆ W i)
      (hIn : ∀ i, MapsTo (f' i) (W i) (interior L))
      (b : D.Index → ℂ → Y)
      (hb : ∀ i z, z ∈ W i → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (b i) z)
      (hbEq : ∀ i z (hz : z ∈ W i), b i z = F ⟨f' i z, interior_subset (hIn i hz)⟩)
      [MeasurableSpace P] [BorelSpace P]
      (a : P) {ξ : P → ℂ → ℂ} (hξ : IsHolQuadDiff ξ)
      (hfin : quadDiffNorm ξ ≠ ⊤) (hne : ξ ≠ 0)
      (w : D.Index → C(Circle, {z : ℂ // z ≠ 0}))
      (o : D.Index → ℤ) (hOrd : ∀ i, -1 ≤ o i)
      (hTurn : ∀ i, nonzeroLoopDegree (w i) = o i + 2)
      (hEval : ∀ i z, (w i z : ℂ) = pbQD (liftQDHol ξ e) (b i)
        ((r i : ℂ) * (z : ℂ)) ((r i : ℂ) * (z : ℂ)) * (Complex.I * ((r i : ℂ) * (z : ℂ))) ^ 2)
      (hFour : HasGenus (PunctureFilling D.cap) 0 → 4 ≤ (Finset.univ.filter fun i => o i = -1).card)
      (y₀ : p ⁻¹' interior K),
      let γ (i : D.Index) := F.comp (placedEndCircle D t r ht htr hr i)
      ∃ i, IsEssentialLoop ((markedRegularOpenToOriginal h.continuous h.forward M j).comp (γ i)) ∧
        ¬ IsPeripheralLoop A ((markedRegularOpenToOriginal h.continuous h.forward M j).comp (γ i)) ∧
        o i + 2 ≤ 4 * (g : ℤ) - 2 + (A.card : ℤ) := by
  intro A' P K L f' Y Y' e T F hinj p hp hFin L' hc hSub G hpL hComp W hW hWd hS hIn b hb hbEq
    _ _ a ξ hξ hfin hne w o hOrd hTurn hEval hFour y₀ γ
  let : T2Space (M j).carrier := (M j).marking.t2Space
  let : Finite D.Index := D.index_finite
  let : T2Space (PunctureFilling D.cap) := D.hausdorff_filling
  let : CompactSpace (PunctureFilling D.cap) := D.compact_filling
  let J : C(L, (M j).carrier) := (ContinuousMap.subtypeVal _).comp (e.comp F)
  have hJ : Injective J := Subtype.val_injective.comp (Subtype.val_injective.comp hinj)
  have hMark (x : L) : J x ∉ A' := (F x : P).2
  let I := (markedRegularOpenToOriginalStep h.continuous h.forward M j).comp G
  obtain ⟨-, hI⟩ := markedRegularOpenToOriginalStep_eq h.continuous h.singularValues h.forward M j
  have hΓ (i : D.Index) (z : Circle) : γ i z = b i ((r i : ℂ) * (z : ℂ)) :=
    (placedEndCircle_chart_eq D t r ht htr hr i F (b i) (hS i)
      ((hIn i).mono subset_rfl interior_subset) (hbEq i)).1 z
  have hCircle (i : D.Index) (z : Circle) : (r i : ℂ) * (z : ℂ) ∈ W i := by
    apply hS i
    rw [← range_complex_mul_circle ((ht i).trans (htr i))]
    exact mem_range_self z
  have hInc (x : Y) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e x :=
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  have hEval' (i : D.Index) (z : Circle) :
      (w i z : ℂ) = pbQD ξ (e ∘ b i) ((r i : ℂ) * (z : ℂ)) ((r i : ℂ) * (z : ℂ)) *
        (Complex.I * ((r i : ℂ) * (z : ℂ))) ^ 2 := by
    rw [hEval, pbQD_diagonal_liftQDHol hξ hInc (hb i _ (hCircle i z))]
  have hMarkedGenus : HasGenus (M j).carrier g :=
    hasGenus_of_homeomorph hg (X := (M j).closedRS) (M j).marking
  have hEx : ¬ IsExceptionalType g A'.card 0 := by simpa only [A', MarkedStructure.card_markImage] using hex
  have hThree : ¬ (g = 0 ∧ A'.card = 3) := by simpa only [A', MarkedStructure.card_markImage] using hthree
  obtain ⟨π, hπ⟩ := exists_isHoloDiscCover_marked (M j) hg hex
  obtain ⟨π', hπ', hπS⟩ := hπ.exists_topological_plane_cover
  have hRemove := exists_plane_covers_of_erase_mark A' hMarkedGenus hEx hThree
  have hPos : ∀ᶠ s : ℝ in 𝓝 0, ∀ i, s < r i := Filter.eventually_all.2 fun i => Iio_mem_nhds ((ht i).trans (htr i))
  obtain ⟨s, hs, hsSmall⟩ := Metric.eventually_nhds_iff_ball.1 hPos
  have hsBall : s / 2 ∈ ball (0 : ℝ) s := by
    rw [mem_ball_zero_iff, Real.norm_of_nonneg (half_pos hs).le]
    exact half_lt_self hs
  have hI' (z : p ⁻¹' interior K) :
      (M j).puncturedMarking A (f.regularIterateMap (A : Set S) 1 (I ⟨z, hSub z.2⟩)) =
        e (F ⟨p z, hpL (hSub z.2)⟩) := by
    rw [show f.regularIterateMap (A : Set S) 1 (I ⟨z, hSub z.2⟩) =
      markedRegularOpenToOriginal h.continuous h.forward M j (T (G ⟨z, hSub z.2⟩)) from congrFun hI _]
    exact (congrFun (puncturedMarking_comp_markedRegularOpenToOriginal h.continuous h.forward M j) _).trans
      (congrArg e (hComp ⟨z, hSub z.2⟩))
  obtain ⟨i, hE, hP, hD⟩ := exists_essential_terminal_cap_of_placed_core hg (M j)
    h.continuous h.singularValues h.forward h.isolated hIslands hIndex D t r ht htr hr
    (half_pos hs) (fun i => (hsSmall _ hsBall i).le) J hJ hMark W hW hWd hIn hCircle
    (fun i => e ∘ b i) (fun i z hz => (hInc _).comp z (hb i z hz))
    (fun i z hz => congrArg (fun x : Y => (e x : (M j).carrier)) (hbEq i z hz))
    (fun i => e.comp (γ i)) (fun i z => congrArg e (hΓ i z)) a hξ hfin hne w o hOrd hTurn hEval'
    hFour hπ' hπS hRemove p hp hFin L' hc hSub I (fun z => congrArg Subtype.val (hI' z)) y₀
  exact ⟨i, (essential_nonperipheral_of_marked_regular_open_loop h.continuous h.forward M j (γ i) hE hP).1,
    (essential_nonperipheral_of_marked_regular_open_loop h.continuous h.forward M j (γ i) hE hP).2, hD⟩

end Thurston
