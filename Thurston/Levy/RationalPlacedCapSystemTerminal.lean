module

public import Thurston.Cylinder.RayTeichBase
public import Thurston.Levy.PlacedCoverCapLoops
public import Thurston.Levy.RationalMarkedPlacedTerminal
public import Thurston.Levy.RationalMarkedCapCore
public import Thurston.Levy.RationalPlacedCoreCover

@[expose] public section

/-! # The rational terminal cap directly from a placed covering system -/

open Set Function Filter Metric Topology MeasureTheory LiZhongQC TauCeti TauCeti.UniversalCover
open scoped Classical ContDiff Manifold ENNReal
noncomputable section
namespace Thurston

universe u

/-- The same placed system supplies the lower winding, the upper
winding, and the actual cover between the two cores. -/
theorem exists_essential_bounded_rational_cap_of_placed_cover_system
    {S B : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
    [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    [TopologicalSpace B] [T2Space B] [PathConnectedSpace B]
    [LocallyPathConnectedSpace B] [SemilocallySimplyConnectedSpace B]
    [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ω B] {b : B}
    {A : Finset S} (hg : HasGenus S 0)
    (hex : ¬ IsExceptionalType 0 A.card 0) (hThree : ¬ (0 = 0 ∧ A.card = 3))
    {f : S → S} {m : ℕ} (hf : Continuous f) (e : S → ℕ)
    (hLocal : ∀ x, IsLocalPowerAt f x (e x)) (hForward : MapsTo f (A : Set S) (A : Set S))
    (hCov : IsCoveringMapOn (f^[m]) ((A : Set S)ᶜ))
    (hFin : ∀ y, (f ⁻¹' {y}).Finite)
    (hFour : ∀ B : Finset S, B ⊆ A → B.card = 4 →
      ∃ a ∈ B, ∃ x : S, x ∉ A ∧ f^[m] x = a ∧ UnramifiedAlong f e m x)
    {k : ℕ} {X : ℕ → Type u} [∀ n, TopologicalSpace (X n)] [∀ n, ChartedSpace ℂ (X n)]
    [∀ n, IsManifold 𝓘(ℂ) ω (X n)]
    {Y : Fin (k + 1) → ℕ → Type u} [∀ j n, TopologicalSpace (Y j n)] [∀ j n, ChartedSpace ℂ (Y j n)]
    [∀ j n, IsManifold 𝓘(ℂ) ω (Y j n)]
    (P : StableConformalPlacements (X := X) b) (D : PuncturedEndAtlas B)
    (H : Fin (k + 1) → Subgroup (FundamentalGroup B b))
    (p : ∀ j : Fin k, SubgroupQuotient b (H j.succ) → SubgroupQuotient b (H j.castSucc))
    (Q : ∀ j, SubgroupQuotient b (H j) → ℂ → ℂ)
    (C : StableCoverCapSystem b D (fun j => subgroupQuotientProj b (H j)) p Q)
    (π : ∀ j n, Y j n → X n) (p' : ∀ n (j : Fin k), Y j.succ n → Y j.castSucc n)
    (q : ∀ j n, Y j n → ℂ → ℂ) (E : PlacedCoverCapSystem P D H p Q C π p' q)
    (u v : Fin (k + 1)) (n : ℕ)
    (limitMap : SubgroupQuotient b (H v) → SubgroupQuotient b (H u)) (hLimit : IsCoveringMap limitMap)
    (hLimitComp : subgroupQuotientProj b (H u) ∘ limitMap = subgroupQuotientProj b (H v))
    (actualMap : Y v n → Y u n)
    (hPlace : ∀ y : puncturedEndCut (C.atlas v) (C.buffer v),
      ∃ hy : limitMap y ∈ puncturedEndCut (C.atlas u) (C.buffer u),
      actualMap (E.placement v n y) = E.placement u n ⟨limitMap y, hy⟩)
    (parent : (C.atlas v).Index → (C.atlas u).Index)
    (deg : (C.atlas v).Index → ℕ) (hDeg : ∀ i, 0 < deg i)
    (hPower : ∀ i z, actualMap (E.loop v i n z) = E.loop u (parent i) n (circlePower (deg i : ℤ) z))
    (hOrder : ∀ i, C.order v i + 2 = (deg i : ℤ) * (C.order u (parent i) + 2))
    (M : Bool → MarkedStructure S)
    (level : Bool → Fin (k + 1)) (h0 : level false = u) (h1 : level true = v)
    (incl : ∀ z : Bool, C(Y (level z) n, puncturedOpens ((M z).markImage A)))
    (hInj : ∀ z, Injective (incl z))
    (hHol : ∀ z x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (incl z) x)
    (original : ∀ z : Bool, C(Y (level z) n, puncturedOpens A))
    (hOriginal : ∀ z y, original z y = ((M z).puncturedMarking A).symm (incl z y))
    (hActual : ∀ y : Y v n, f^[m] (original true (cast (congrArg (fun j => Y j n) h1.symm) y) : S) =
      (original false (cast (congrArg (fun j => Y j n) h0.symm) (actualMap y)) : S))
    (hEmbed : ∀ j, IsClosedEmbedding (E.placement j n))
    (hChart : ∀ j i z, z ∈ E.U j i → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (E.chart j i n) z)
    (hWind : ∀ j i, ∃ w : C(Circle, {z : ℂ // z ≠ 0}),
      nonzeroLoopDegree w = C.order j i + 2 ∧
      ∀ z : Circle, (w z : ℂ) = pbQD (q j n) (E.chart j i n)
        ((C.radius j i : ℂ) * (z : ℂ)) ((C.radius j i : ℂ) * (z : ℂ)) *
        (Complex.I * ((C.radius j i : ℂ) * (z : ℂ))) ^ 2)
    (hIndex : ∀ z, letI : T2Space (M z).carrier := (M z).marking.t2Space
      HasBorderedQuadraticIndex (M z).carrier)
    [∀ z, MeasurableSpace (puncturedOpens ((M z).markImage A))]
    [∀ z, BorelSpace (puncturedOpens ((M z).markImage A))]
    (a : ∀ z, puncturedOpens ((M z).markImage A))
    (ξ : ∀ z, puncturedOpens ((M z).markImage A) → ℂ → ℂ)
    (hξ : ∀ z, IsHolQuadDiff (ξ z)) (hξfin : ∀ z, quadDiffNorm (ξ z) ≠ ⊤)
    (hξne : ∀ z, ξ z ≠ 0) (hξη : ∀ z, q (level z) n = liftQDHol (ξ z) (incl z)) :
    ∃ i : (C.atlas (level false)).Index, let γ := (original false).comp (E.loop (level false) i n)
      IsEssentialLoop γ ∧ ¬ IsPeripheralLoop A γ ∧ C.order (level false) i + 2 ≤ (A.card : ℤ) - 2 := by
  subst u v
  let L (j : Fin (k + 1)) := puncturedEndCut (C.atlas j) (C.buffer j)
  let K (j : Fin (k + 1)) := puncturedEndCut (C.atlas j) (C.radius j)
  let J (z : Bool) := (incl z).comp (E.placement (level z) n)
  let Z (z : Bool) : C(L (level z), S) :=
    ((M z).marking.symm : C((M z).carrier, S)).comp ((ContinuousMap.subtypeVal _).comp (J z))
  have hZ (z : Bool) (y : L (level z)) : Z z y = original z (E.placement (level z) n y) := by
    exact (congrArg Subtype.val (hOriginal z (E.placement (level z) n y))).symm
  let A' (z : Bool) := ((C.atlas (level z)).Index)
  let (z : Bool) : Finite (A' z) := (C.atlas (level z)).index_finite
  let (z : Bool) : Fintype (A' z) := Fintype.ofFinite _
  let (z : Bool) : T2Space (PunctureFilling (C.atlas (level z)).cap) := (C.atlas (level z)).hausdorff_filling
  let W (z : Bool) := Z z '' ((Subtype.val : L (level z) → _) ⁻¹' K (level z))
  have hW (z : Bool) := by
    choose w hDegW hEval using hWind (level z)
    let T (i : A' z) (s : ℂ) := incl z (E.chart (level z) i n s)
    have hT (i : A' z) (s : ℂ) (hs : s ∈ E.U (level z) i) :
        MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (T i) s :=
      (hHol z _).comp s (hChart _ _ _ hs)
    have hh (i : A' z) (w : Circle) : ((C.radius (level z) i : ℂ) * (w : ℂ)) ∈ E.U (level z) i := by
      apply E.U_sphere
      rw [← range_complex_mul_circle ((C.radii (level z) i).1.trans (C.radii (level z) i).2.1)]
      exact mem_range_self w
    have hEv (i : A' z) (s : Circle) : (w i s : ℂ) =
        pbQD (ξ z) (T i) ((C.radius (level z) i : ℂ) * (s : ℂ)) ((C.radius (level z) i : ℂ) * (s : ℂ)) *
          (Complex.I * ((C.radius (level z) i : ℂ) * (s : ℂ))) ^ 2 := by
      rw [hEval i s, hξη z, pbQD_diagonal_liftQDHol (hξ z) (hHol z) (hChart _ _ _ (hh i s))]
      rfl
    exact exists_marked_cap_core_with_winding hg (M z) (hIndex z) (C.atlas (level z))
      (C.buffer (level z)) (C.radius (level z)) (fun i => (C.radii (level z) i).1)
      (fun i => (C.radii (level z) i).2.1) (fun i => (C.radii (level z) i).2.2)
      (J z) ((hInj z).comp (hEmbed _).injective) (E.U (level z)) (E.U_open _)
      (E.U_disc _) (E.U_sphere _) (E.inside _) T hT
      (fun i s hs => congrArg (incl z) (E.chart_eq _ i n s hs)) (a z)
      (hξ z) (hξfin z) (hξne z) w (C.order _) (C.order_ge _) hDegW hEv
  obtain ⟨core, T, F, H₀, D₀, hK, hSide, hMatch, hβ, hPole, hBound, hTurn⟩ := hW false
  obtain ⟨core', _, _, _, D₁, _, _, _, hβ', hPole', _, hTurn'⟩ := hW true
  have hJ (z : Bool) : Injective (Z z) :=
    (M z).marking.symm.injective.comp (Subtype.val_injective.comp ((hInj z).comp (hEmbed _).injective))
  have hKL (j : Fin (k + 1)) : K j ⊆ interior (L j) := by
    let : Finite (C.atlas j).Index := (C.atlas j).index_finite
    let : T2Space (PunctureFilling (C.atlas j).cap) := (C.atlas j).hausdorff_filling
    let : CompactSpace (PunctureFilling (C.atlas j).cap) := (C.atlas j).compact_filling
    exact punctured_core_subset_interior_of_smaller_radii _ (C.atlas j).embedding (C.atlas j).disjoint
      (fun i => (C.radii j i).1) (fun i => (C.radii j i).2.2) (fun i => (C.radii j i).2.1)
  have hPre : limitMap ⁻¹' K (level false) = K (level true) := by
    change limitMap ⁻¹' puncturedEndCut (C.atlas (level false)) (C.radius (level false)) =
      puncturedEndCut (C.atlas (level true)) (C.radius (level true))
    rw [← C.base_preimage_radius (level false), ← C.base_preimage_radius (level true), ← preimage_comp, hLimitComp]
  have hPreInt : limitMap ⁻¹' interior (K (level false)) = interior (K (level true)) := by
    rw [hLimit.isLocalHomeomorph.isOpenMap.preimage_interior_eq_interior_preimage hLimit.continuous, hPre]
  obtain ⟨hMaps, j, r, hr, hrComm, hrRange⟩ := exists_covering_of_compatible_placed_core_interiors
    (hKL _) (hKL _) (Z false) (Z true) (hJ false) (hJ true)
    (fun x => (hZ false x).symm ▸ (original false (E.placement _ n x)).2)
    (fun x => (hZ true x).symm ▸ (original true (E.placement _ n x)).2)
    (K := W false) (L := W true) rfl rfl limitMap hLimit hPre hPreInt (f^[m])
    (fun z hz => (hPlace ⟨z, hz⟩).choose)
    (fun y => by
      rw [hZ true, hZ false]
      exact (hActual (E.placement _ n y)).trans
        (congrArg (fun x => (original false x : S)) (hPlace y).choose_spec))
  let s := SubgroupQuotient.basepointFiber b (H (level true))
  have hs : (s : SubgroupQuotient b (H (level true))) ∈ limitMap ⁻¹' interior (K (level false)) := by
    rw [hPreInt]
    change (s : SubgroupQuotient b (H (level true))) ∈
      interior (puncturedEndCut (C.atlas (level true)) (C.radius (level true)))
    rw [← C.base_preimage_radius (level true)]
    exact preimage_interior_subset_interior_preimage (isCoveringMap_subgroupQuotientProj _ _).continuous
      (show subgroupQuotientProj b (H (level true)) s ∈ interior _ from s.2.symm ▸ C.base_mem)
  obtain ⟨ι, hπ⟩ := exists_isHoloDiscCover_marked (MarkedStructure.base S) hg hex
  obtain ⟨ι', hι', hι'S⟩ := hπ.exists_topological_plane_cover
  have hiA : (MarkedStructure.base S).markImage A = A :=
    Finset.ext fun x => (MarkedStructure.base S).mem_markImage A x
  have hπ' : ∃ p : ℂ → puncturedOpens A, IsCoveringMap p ∧ Surjective p := hiA ▸ ⟨ι', hι', hι'S⟩
  obtain ⟨b₀, hb₀, hbS⟩ := hπ'
  have hPower' (i : A' true) (z : Circle) : f^[m] (core'.boundary i z : S) =
      (core.boundary (parent i) (circlePower (deg i : ℤ) z) : S) := by
    let w := circlePower (deg i : ℤ) z
    calc
      _ = f^[m] (original true (E.loop (level true) i n z) : S) :=
        congrArg (f^[m]) ((hβ' i z).trans (hZ true _))
      _ = (original false (E.loop (level false) (parent i) n w) : S) :=
        (hActual (E.loop (level true) i n z)).trans (congrArg
          (fun x => (original false x : S)) (hPower i z))
      _ = _ := ((hβ (parent i) w).trans (hZ false _)).symm
  obtain ⟨i, hi, hPer⟩ := exists_essential_rational_cap_of_two_placed_cores hg core core' hK hSide F H₀ hMatch
    D₀ D₁ (C.order _) (C.order _) hPole hPole' (C.four_poles _) hTurn hTurn'
    hb₀ hbS (exists_plane_covers_of_erase_mark A hg hex hThree)
    hf e hLocal hForward hCov hFin hFour hMaps hr j hrComm hrRange ⟨s, hs⟩ parent deg hDeg hPower' hOrder
  have hEq : core.boundary i = (original false).comp (E.loop (level false) i n) := by
    apply ContinuousMap.ext
    intro z
    apply Subtype.ext
    exact (hβ i z).trans (hZ false _)
  exact ⟨i, hEq ▸ hi, hEq ▸ hPer, by have hB := hBound i; norm_num at hB; omega⟩

end Thurston
