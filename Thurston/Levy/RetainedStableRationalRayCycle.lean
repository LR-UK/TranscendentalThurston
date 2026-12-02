module

public import Thurston.Levy.RetainedStableMarkedRayCapTower
public import Thurston.Levy.RationalPlacedCapSystemTerminal
public import Thurston.Levy.RationalCapTowerPower

@[expose] public section

/-! # The cylinder-free rational ray yields a marked Lévy cycle -/

open Set Filter Function Metric Topology MeasureTheory LiZhongQC TauCeti TauCeti.UniversalCover SurfaceDynamics
open scoped ContDiff Manifold ENNReal Classical
noncomputable section
namespace Thurston

universe u

set_option maxHeartbeats 3000000 in
/-- Retain the rational ray to depth N+m. Its intermediate level N
has an essential cap by the four-pole argument, so the first N levels
give the marked Lévy cycle. -/
theorem hasLevyCycle_of_retained_stable_marked_rational_ray
    {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
    [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    {f : LocalMap S} {A : Finset S} {r : ℕ}
    (hg : HasGenus S 0) (hex : ¬ IsExceptionalType 0 A.card 0) (hthree : ¬ (0 = 0 ∧ A.card = 3))
    (h : PullbackHyp (A : Set S) f)
    (m : ℕ) (hTotal : Continuous f.totalize) (hForward : MapsTo f.totalize (A : Set S) (A : Set S))
    (e : S → ℕ) (hLocal : ∀ x, IsLocalPowerAt f.totalize x (e x))
    (hCov : IsCoveringMapOn (f.totalize^[m]) ((A : Set S)ᶜ))
    (hFin : ∀ y, (f.totalize ⁻¹' {y}).Finite)
    (hFour : ∀ B : Finset S, B ⊆ A → B.card = 4 →
      ∃ a ∈ B, ∃ x : S, x ∉ A ∧ f.totalize^[m] x = a ∧ UnramifiedAlong f.totalize e m x)
    (hPack : CurveClassPackingBound A r)
    (M : ℝ → ℕ → MarkedStructure S) (m₀ : ℕ → MarkedStructure S)
    (x : ∀ t j, puncturedOpens ((M t j).markImage A))
    [∀ (t : ℝ) (j : ℕ), Nonempty (puncturedOpens ((M t j).markImage A))]
    [μ : ∀ (t : ℝ) (j : ℕ), MeasurableSpace (puncturedOpens ((M t j).markImage A))]
    [∀ (t : ℝ) (j : ℕ), BorelSpace (puncturedOpens ((M t j).markImage A))]
    [∀ (t : ℝ) (j : ℕ), SecondCountableTopology (puncturedOpens ((M t j).markImage A))]
    (G F : SimpleClass A → ℝ≥0∞) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (q : ∀ t, puncturedOpens ((M t 0).markImage A) → ℂ → ℂ) (hq : ∀ t, IsHolQuadDiff (q t))
    (hLength : ∀ t ≥ 0, HasRegularRayLengthBound (M t 0) (q t) t G F)
    (hDist : ∀ t ≥ 0, ∀ j, MarkedStructure.teichDist (A : Set S) (M t j) (m₀ j) ≤ t)
    (hV : ∀ t ≥ 0, ∀ j, normSq (M t j) G ≤ C * ENNReal.ofReal (Real.exp (-(2 * t))))
    (hH : ∀ j, normSq (m₀ j) F ≠ ⊤)
    (hIndex : ∀ t j, HasBorderedQuadraticIndex (M t j).carrier)
    (k : ℕ) (hk : k = r * (1 + Nat.log 2 (A.card - 2)) + m)
    (hM : ∀ t, IsPullbackChain f (M t) k)
    (ζ : ∀ t, puncturedOpens ((M t k).markImage A) → ℂ → ℂ) (hζ : ∀ t, IsHolQuadDiff (ζ t))
    (R : RetainedStableRayChart.{u, u, u}
      (fun t => puncturedCompositeDomain f (M t) A k)
      (fun t => puncturedCompMap f (M t) A k (x t 0))
      (fun t => quadAreaMeasure (q t)) (fun t => quadAreaMeasure (ζ t)))
    (hNorm : ∀ n, quadDiffNorm (ζ (R.time n)) ≤ C)
    (hUnit : ∀ n, quadDiffNorm (q (R.time n)) = 1)
    (hLoss : @Filter.Tendsto ℕ ℝ (fun n => retainedSheetAngularDefect (q (R.time n)) (ζ (R.time n))
      (puncturedCompMap f (M (R.time n)) A k (x (R.time n) 0))
      (puncturedRegularRayDomain f A (M (R.time n)) k (x (R.time n) 0) (q (R.time n)))) atTop (𝓝 0)) :
    HasLevyCycle h.forward := by
  let D := 4 * (0 : ℕ) + A.card - 2
  let N := r * (1 + Nat.log 2 D)
  have hk' : k = N + m := by simpa [N, D] using hk
  have hNk : N ≤ k := by omega
  let := R.topo
  let := R.charts
  let := R.complex
  let := R.hausdorff
  let := R.connected
  let := R.secondCountable
  let : LocallyPathConnectedSpace R.B := ChartedSpace.locallyPathConnectedSpace ℂ _
  let : SemilocallySimplyConnectedSpace R.B := semilocallySimplyConnectedSpace_complex_surface _
  obtain ⟨σ, hσ, η, ξ, H, L, B, K, E, hξ, hξne, hQ, hL⟩ :=
    exists_placed_cap_tower_of_retained_stable_marked_ray h M x hC q hq k hM ζ hζ R hNorm hUnit hLoss
  let M' (n : ℕ) := M (R.time n)
  let x' (n : ℕ) := x (R.time n)
  let I := Set.Iic k
  let J := Fin (k + 2)
  let X (n : ℕ) : Type u := puncturedOpens ((M' n 0).markImage A)
  let Y (j : I) (n : ℕ) : Type u := puncturedCompositeOpen (A := A) h.continuous (M' n) j
  let idx : J → WithBot I := withBotIicLevel k
  let π₀ (j : I) (n : ℕ) : C(Y j n, X n) :=
    ⟨fun y => puncturedCompMap f (M' n) A j (x' n 0) y,
      (isCoveringMap_puncturedCompMap h.continuous h.singularValues h.forward (M' n) j (x' n 0)).continuous⟩
  let step (n : ℕ) {i j : I} (hij : i ≤ j) : C(Y j n, Y i n) :=
    markedPuncturedIterateBetween h.continuous h.singularValues h.forward (M' n) hij
  let T (n : ℕ) {i j : J} (hij : i ≤ j) :=
    CoverTowerWithBase.between π₀ step (σ n) (monotone_withBotIicLevel k hij)
  let G₀ (j : J) := subgroupQuotientProj R.b (H j)
  have hLId (j : J) (x : SubgroupQuotient R.b (H j)) : L (i := j) (j := j) le_rfl x = x := by
    have hEq := (isCoveringMap_subgroupQuotientProj R.b (H j)).eq_of_comp_eq
      (L (i := j) (j := j) le_rfl).continuous continuous_id (hL (i := j) (j := j) le_rfl).2.2
      (SubgroupQuotient.basepoint R.b (H j)) (hL (i := j) (j := j) le_rfl).2.1
    exact congrFun hEq x
  have hLComp {i j l : J} (hij : i ≤ j) (hjl : j ≤ l) (x : SubgroupQuotient R.b (H l)) :
      L (hij.trans hjl) x = L hij (L hjl x) := by
    apply congrFun ((isCoveringMap_subgroupQuotientProj R.b (H i)).eq_of_comp_eq
      (L (hij.trans hjl)).continuous ((L hij).continuous.comp (L hjl).continuous) ?_
      (SubgroupQuotient.basepoint R.b (H l)) ?_) x
    · funext y
      calc
        G₀ i (L (hij.trans hjl) y) = G₀ l y := congrFun (hL (hij.trans hjl)).2.2 y
        _ = G₀ j (L hjl y) := (congrFun (hL hjl).2.2 y).symm
        _ = G₀ i (L hij (L hjl y)) := (congrFun (hL hij).2.2 _).symm
    · change L (hij.trans hjl) _ = L hij (L hjl _)
      rw [(hL (hij.trans hjl)).2.1, (hL hjl).2.1, (hL hij).2.1]
  have hTId (n : ℕ) (i : J) (z : CoverTowerWithBase X Y (idx i) (σ n)) :
      T n (i := i) (j := i) le_rfl z = z := by
    apply congrFun (congrArg DFunLike.coe
      (CoverTowerWithBase.between_self π₀ step ?_ (σ n) (idx i))) z
    intro l j
    apply ContinuousMap.ext
    intro y
    let e' := markedPuncturedRegularIterateEquiv h.continuous h.forward (M' l) j
    change e' (f.regularIterateBetween (A : Set S) (i := (j : ℕ)) (j := (j : ℕ))
      le_rfl (e'.symm y)) = y
    calc
      _ = e' (e'.symm y) := by
        apply congrArg e'
        apply Subtype.ext
        simp only [LocalMap.regularIterateBetween_val, Nat.sub_self, Function.iterate_zero, id_eq]
      _ = y := e'.apply_symm_apply y
  have hTComp (n : ℕ) {i j l : J} (hij : i ≤ j) (hjl : j ≤ l)
      (z : CoverTowerWithBase X Y (idx l) (σ n)) : T n (hij.trans hjl) z = T n hij (T n hjl z) := by
    symm
    apply congrFun (congrArg DFunLike.coe (CoverTowerWithBase.between_comp π₀ step
      (fun l i j hij => ContinuousMap.ext fun y => congrFun (puncturedCompMap_comp_markedPuncturedIterateBetween
        h.continuous h.singularValues h.forward (M' l) (x' l 0) hij) y)
      (fun l _ _ _ hi hj => markedPuncturedIterateBetween_comp h.continuous h.singularValues h.forward (M' l) hi hj)
      (σ n) (monotone_withBotIicLevel k hij) (monotone_withBotIicLevel k hjl))) z
  let i₀ : I := ⟨N, hNk⟩
  let i₁ : I := ⟨k, show k ≤ k from le_rfl⟩
  let j₀ : J := ⟨N + 1, by omega⟩
  let j₁ : J := ⟨k + 1, by omega⟩
  have hGap : (j₀ : ℕ) + m < k + 2 := by dsimp [j₀]; omega
  have hj₀₁ : j₀ ≤ j₁ := Nat.succ_le_succ hNk
  let kFromGap : {j : J // j₀ ≤ j} := ⟨⟨(j₀ : ℕ) + m, hGap⟩, Nat.le_add_right _ _⟩
  let kFinal : {j : J // j₀ ≤ j} := ⟨j₁, hj₀₁⟩
  have hGapEq : kFromGap = kFinal := Subtype.ext (Fin.ext (by
    change N + 1 + m = k + 1
    omega))
  have hTerm : ∀ᶠ n in atTop, ∃ i : (K.atlas j₀).Index,
      let γ := (markedRegularOpenToOriginal h.continuous h.forward (M' (σ n)) N).comp (E.loop j₀ i n)
      IsEssentialLoop γ ∧ ¬ IsPeripheralLoop A γ ∧ K.order j₀ i + 2 ≤ D := by
    filter_upwards [E.placed_embedding, E.step_placement, E.chart_hol, E.windings, E.eventually_step_power,
      hσ.tendsto_atTop.eventually (hξne i₀), hσ.tendsto_atTop.eventually (hξne i₁)] with
      n hEmb hPlace' hChart hWind hPower' hNe₀ hNe₁
    let Place (j : {j : J // j₀ ≤ j}) : Prop :=
      ∀ y : puncturedEndCut (K.atlas j) (K.buffer j),
        ∃ hy : L j.2 y ∈ puncturedEndCut (K.atlas j₀) (K.buffer j₀),
          T n j.2 (E.placement j n y) = E.placement j₀ n ⟨L j.2 y, hy⟩
    have hLocalPlace : Place kFromGap :=
      placed_core_compatibility_of_steps
        (fun j => puncturedEndCut (K.atlas j) (K.buffer j)) (fun j => E.placement j n)
        (fun {_ _} h x => L h x) (fun {_ _} h x => T n h x)
        hLId (hTId n) @hLComp (@hTComp n) hPlace' j₀ m hGap
    have hPlace : Place kFinal := Eq.mp (congrArg Place hGapEq) hLocalPlace
    let Power (j : {j : J // j₀ ≤ j}) : Prop :=
      ∀ a : (K.atlas j).Index, ∃ b : (K.atlas j₀).Index, ∃ d : ℕ, 0 < d ∧
        (∀ z : Circle, T n j.2 (E.loop j a n z) = E.loop j₀ b n (circlePower (d : ℤ) z)) ∧
        K.order j a + 2 = (d : ℤ) * (K.order j₀ b + 2)
    have hLocalPow : Power kFromGap :=
      exists_cap_power_and_order_of_steps (fun j i z => E.loop j i n z) K.order
        K.parent K.degree K.degree_pos (fun {_ _} h x => T n h x)
        (hTId n) (@hTComp n) hPower' K.order_power j₀ m hGap
    have hPow : Power kFinal := Eq.mp (congrArg Power hGapEq) hLocalPow
    dsimp only [Power, kFinal] at hPow
    choose parent deg hDeg hPower hOrder using hPow
    let level (a : Bool) : J := if a then j₁ else j₀
    let Jorig (a : Bool) : I := if a then i₁ else i₀
    let M₀ (a : Bool) := M' (σ n) (Jorig a)
    let iota : ∀ a : Bool, C(CoverTowerWithBase X Y (idx (level a)) (σ n), puncturedOpens ((M₀ a).markImage A))
      | false => ContinuousMap.subtypeVal _
      | true => ContinuousMap.subtypeVal _
    let original : ∀ a : Bool, C(CoverTowerWithBase X Y (idx (level a)) (σ n), puncturedOpens A)
      | false => markedRegularOpenToOriginal h.continuous h.forward (M' (σ n)) N
      | true => markedRegularOpenToOriginal h.continuous h.forward (M' (σ n)) k
    let (a : Bool) : MeasurableSpace (puncturedOpens ((M₀ a).markImage A)) :=
      inferInstanceAs (MeasurableSpace (puncturedOpens ((M (R.time (σ n)) (Jorig a)).markImage A)))
    let (a : Bool) : BorelSpace (puncturedOpens ((M₀ a).markImage A)) :=
      inferInstanceAs (BorelSpace (puncturedOpens ((M (R.time (σ n)) (Jorig a)).markImage A)))
    have hOrig (a : Bool) y : original a y = ((M₀ a).puncturedMarking A).symm (iota a y) := by
      cases a <;> apply ((M₀ _).puncturedMarking A).injective <;>
        rw [Homeomorph.apply_symm_apply] <;>
        exact congrFun (puncturedMarking_comp_markedRegularOpenToOriginal
          h.continuous h.forward (M' (σ n)) _) _
    have hActual (y : CoverTowerWithBase X Y (idx j₁) (σ n)) :
        f.totalize^[m] (original true y : S) = (original false (T n hj₀₁ y) : S) := by
      let w := (markedPuncturedRegularIterateEquiv h.continuous h.forward (M' (σ n)) k).symm y
      change f.totalize^[m] (w : S) =
        ((markedPuncturedRegularIterateEquiv h.continuous h.forward (M' (σ n)) N).symm
          ((markedPuncturedRegularIterateEquiv h.continuous h.forward (M' (σ n)) N)
            (f.regularIterateBetween (A : Set S) hNk w)) : S)
      rw [Homeomorph.symm_apply_apply, LocalMap.regularIterateBetween_val, show k - N = m by omega]
    have hNorm' (a : Bool) : quadDiffNorm (ξ (Jorig a) (σ n)) ≠ ⊤ :=
      ne_top_of_le_ne_top (max_lt (lt_top_iff_ne_top.2 hC) ENNReal.one_lt_top).ne
        (hξ (Jorig a) (σ n)).2.1
    have hNe (a : Bool) : ξ (Jorig a) (σ n) ≠ 0 := by
      cases a
      · exact hNe₀
      · exact hNe₁
    obtain ⟨i, hi, hPer, hBd⟩ := exists_essential_bounded_rational_cap_of_placed_cover_system
      hg hex hthree hTotal e hLocal hForward hCov hFin hFour
      (R.placements.alongSubsequence σ hσ) R.ends H (fun j => L (Fin.castSucc_le_succ j)) B K _ _ _ E
      j₀ j₁ n (L hj₀₁) (hL hj₀₁).1 (hL hj₀₁).2.2 (T n hj₀₁) hPlace
      parent deg hDeg hPower hOrder M₀ level rfl rfl iota
      (fun a => by cases a <;> exact Subtype.val_injective)
      (fun a y => by cases a <;> exact (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
      original hOrig hActual hEmb hChart hWind (fun a => hIndex (R.time (σ n)) (Jorig a))
      (fun a => x' (σ n) (Jorig a)) (fun a => ξ (Jorig a) (σ n))
      (fun a => (hξ (Jorig a) (σ n)).1) hNorm' hNe
      (fun a => by cases a <;> exact (hξ _ (σ n)).2.2)
    change K.order j₀ i + 2 ≤ (A.card : ℤ) - 2 at hBd
    refine ⟨i, hi, hPer, hBd.trans ?_⟩
    dsimp [D]
    omega
  exact hasLevyCycle_of_sampled_placed_marked_cap_system_and_terminal hg hex h k hNk
    hPack M' x' σ m₀ (fun n => R.time (σ n)) (fun n => R.time_nonneg (σ n))
    (fun n => hDist _ (R.time_nonneg (σ n))) G F hC (fun n => hV _ (R.time_nonneg (σ n))) hH
    (fun n => q (R.time n)) (fun n => hq _) (fun n => hLength _ (R.time_nonneg (σ n)))
    η (R.placements.alongSubsequence σ hσ) R.ends (R.collarGeometry.alongSubsequence σ hσ)
    H (fun j => L (Fin.castSucc_le_succ j)) B hQ K E (fun n => hM _)
    hTerm

end Thurston
