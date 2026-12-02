module

public import Thurston.Proof.ChallengeMeasuredGeometry
public import Thurston.Proof.MarkedExtremalSegment
public import Thurston.Proof.ChallengeRayNormFromHeights

@[expose] public section

open Set Function Topology LiZhongQC Thurston Thurston.TeichM
open scoped Manifold ContDiff ENNReal

noncomputable section
namespace TranscendentalThurston

universe u
variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  {A : Finset S} {g : ℕ} (hg : HasGenus S g) (hex : ¬ IsExceptionalType g A.card 0)

local notation "O" => publicMarkedStructure (MarkedStructure.base S)
local notation "T" => TeichM S A hg hex
local notation "Geom" => MeasuredFoliationGeometry surfacePredicates (A : Set S) O

/-- Unit-area vertical data on an extremal segment attain the
distance-ratio witness for the two endpoints. -/
theorem exists_nativeVerticalPair_of_pos_dist (G : Geom)
    (hSim : ∀ m : MarkedStructure S,
      HasSimultaneousHeightApproximation surfacePredicates (A : Set S) (publicMarkedStructure m))
    (x y : T) (hPos : 0 < dist x y) :
    ∃ F : FiniteMF (baseMarkedPoint A), foliationNorm hg hex y F = 1 ∧
      foliationNorm hg hex x F = Real.exp (-dist x y) := by
  induction x using Quotient.inductionOn with
  | h m =>
    induction y using Quotient.inductionOn with
    | h n =>
      let Y := n.toLZ A hg
      let X := m.toLZ A hg
      let x : T := Quotient.mk _ m
      let y : T := Quotient.mk _ n
      let t := dist x y
      have hD : t = teichDistanceFT (Quot.mk _ Y) (Quot.mk _ X) := by
        calc
          t = dist y x := dist_comm x y
          _ = teichDistanceFT (toLZTeich hg y) (toLZTeich hg x) :=
            (TeichM.dist_def hg hex y x).trans (Teich.dist_eq_teichDistanceFT hg hex y x)
          _ = _ := rfl
      have hPos' : 0 < teichDistanceFT (Quot.mk _ Y) (Quot.mk _ X) := hD ▸ hPos
      obtain ⟨f, q, r, hMark, hT, hUnit⟩ := exists_unitArea_teichmullerComparison hex Y X hPos'
      rw [← hD] at hT
      let h := Y.marking.trans f
      have hQC : IsQCRS h := s28q_isQCRS_trans Y.qc hT.qc
      obtain ⟨m', j, hm', hj, hE⟩ :=
        exists_exact_compact_marked_representative_of_homotopic_marking hg hex x X rfl h hQC hMark.symm
      obtain ⟨r', hr'⟩ := utm_x_teichmullerMap_trans hT hj
      have hF : f.trans j = (n.puncturedMarking A).symm.trans (m'.puncturedMarking A) := by
        apply Homeomorph.ext
        intro z
        have he := hE ((n.puncturedMarking A).symm z)
        change j (f ((n.puncturedMarking A) ((n.puncturedMarking A).symm z))) =
          m'.puncturedMarking A ((n.puncturedMarking A).symm z) at he
        change j (f z) = m'.puncturedMarking A ((n.puncturedMarking A).symm z)
        have hz : (n.puncturedMarking A) ((n.puncturedMarking A).symm z) = z :=
          (n.puncturedMarking A).apply_symm_apply z
        rwa [hz] at he
      rw [hF] at hr'
      let V := puncturedOpens (n.markImage A)
      let W := puncturedOpens (m'.markImage A)
      letI : SecondCountableTopology n.carrier := n.marking.symm.secondCountableTopology
      letI : SecondCountableTopology m'.carrier := m'.marking.symm.secondCountableTopology
      letI : SecondCountableTopology Y.X.carrier := inferInstanceAs (SecondCountableTopology V)
      letI : MeasurableSpace V := borel V
      letI : BorelSpace V := ⟨rfl⟩
      letI : MeasurableSpace Y.X.carrier := borel Y.X.carrier
      letI : BorelSpace Y.X.carrier := ⟨rfl⟩
      letI : MeasurableSpace W := borel W
      letI : BorelSpace W := ⟨rfl⟩
      let Q := toPublicMarkedDifferential n q hr'.initial (hUnit.trans_ne ENNReal.one_ne_top)
      let FF := (G.hubbardMasur (publicMarkedStructure n)).choose Q
      have hArea : HasQuadraticArea (n.marking '' (A : Set S))ᶜ Q.1 1 := by
        rw [← puncturedMarkingCarrier n, ← hUnit]
        exact hasQuadraticArea_ambient hr'.initial
      have hFoliation := (G.hubbardMasur (publicMarkedStructure n)).choose_spec Q
      have hScaled := foliationNormSq_decay_of_actual_stretch G n m' hPos.le hr' hUnit (hSim n) (hSim m')
      have hNorm : foliationNormSq surfacePredicates (publicMarkedStructure n) FF.1 = 1 := by
        have hHolo := Q.2.1
        have hArea' := hFoliation.1
        change IsHolomorphicDifferential 2 (n.marking '' (A : Set S))ᶜ Q.1 at hHolo
        change HasQuadraticArea (n.marking '' (A : Set S))ᶜ Q.1
          (foliationNormSq surfacePredicates (publicMarkedStructure n) FF.1) at hArea'
        rw [← puncturedMarkingCarrier n] at hHolo hArea' hArea
        exact (quadDiffNorm_restrictDifferential V hHolo hArea').symm.trans
          (quadDiffNorm_restrictDifferential V hHolo hArea)
      refine ⟨publicNativeFoliationEquiv A FF, ?_, ?_⟩
      · change Real.sqrt (normSq n (foliationCoordinates A FF.1)).toReal = 1
        rw [← foliationNormSq_eq_native, hNorm, ENNReal.toReal_one, Real.sqrt_one]
      · change foliationNorm hg hex x _ = Real.exp (-t)
        rw [← hm']
        change Real.sqrt (normSq m' (foliationCoordinates A FF.1)).toReal = _
        rw [← foliationNormSq_eq_native, hScaled, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
        have hExp : Real.exp (-2 * t) = Real.exp (-t) ^ 2 := by
          rw [pow_two, ← Real.exp_add]
          congr 1
          ring
        rw [hExp, Real.sqrt_sq (Real.exp_nonneg _)]

/-- Every positive-complexity marked surface has a unit foliation,
and the extremal segment supplies the second equality when distance
is positive. -/
theorem exists_nativeVerticalPair (G : Geom)
    (hSim : ∀ m : MarkedStructure S,
      HasSimultaneousHeightApproximation surfacePredicates (A : Set S) (publicMarkedStructure m))
    (hthree : ¬ (g = 0 ∧ A.card = 3)) (x y : T) :
    ∃ F : FiniteMF (baseMarkedPoint A), foliationNorm hg hex y F = 1 ∧
      foliationNorm hg hex x F = Real.exp (-dist x y) := by
  by_cases h : x = y
  · subst x
    have hUnit : ∃ F : FiniteMF (baseMarkedPoint A), foliationNorm hg hex y F = 1 := by
      by_cases hy : y = baseMarkedPoint A
      · subst y
        obtain ⟨e, o, ray, init, -, -, -, hN, -, -, hOnto, -⟩ :=
          exists_continuous_unitArea_geodesic_rays hg hex hthree
        obtain ⟨q, -⟩ := hOnto o
        exact ⟨publicVertical hg hex G e (init q), publicVertical_base hg hex G e _ (hN q)⟩
      · obtain ⟨F, hF, -⟩ :=
          exists_nativeVerticalPair_of_pos_dist hg hex G hSim (baseMarkedPoint A) y
            (dist_pos.mpr (Ne.symm hy))
        exact ⟨F, hF⟩
    obtain ⟨F, hF⟩ := hUnit
    exact ⟨F, hF, by simpa only [dist_self, neg_zero, Real.exp_zero] using hF⟩
  · exact exists_nativeVerticalPair_of_pos_dist hg hex G hSim x y (dist_pos.mpr h)

end TranscendentalThurston

