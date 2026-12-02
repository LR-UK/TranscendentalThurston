module

public import Thurston.Obstruction.ConnectedThurstonCriterion
public import Thurston.Obstruction.PerronAnnuli
public import Thurston.PartialMap.MarkedPeripheralLift
public import Thurston.Modulus.MarkedModulusPositivity
public import Thurston.Obstruction.LargeAnnuliFromCollars

@[expose] public section

/-! # An ordinary obstruction excludes a realisation by large annuli -/

open Set Function Filter Topology Matrix LiZhongQC SurfaceDynamics
open scoped Manifold ContDiff ENNReal

noncomputable section
namespace Thurston

universe u
variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  {A : Finset S} {g : ℕ} {f : LocalMap S}

/-- A family of distinct disjoint essential curve classes can be represented by
disjoint annuli of prescribed lower moduli in some marked structure. -/
def HasLargeMarkedAnnuli (A : Finset S) : Prop :=
  ∀ {ι : Type u} [Fintype ι] (c : ι → CurveRep A),
    Injective (fun i => (Quotient.mk _ (c i) : SimpleClass A)) →
    Pairwise (fun i j => loopInt (c i).loop (c j).loop = 0) →
    ∀ (v : ι → ℝ), 0 ≤ v →
    ∃ (m : MarkedStructure S) (D : {j // 0 < v j} → ConfAnnulus (puncturedOpens (m.markImage A))),
      (∀ j, (D j).HasCore ((m.puncturedMarking A : C(_, _)).comp (c j.1).loop)) ∧
      (Pairwise fun i j => Disjoint (D i).image (D j).image) ∧
      ∀ j, ENNReal.ofReal (v j.1) ≤ (D j).mod

namespace TeichM

/-- One collar stretch supplies all prescribed moduli for a multicurve. -/
theorem hasLargeMarkedAnnuli_of_nonexceptional
    (hg : HasGenus S g) (hex : ¬ IsExceptionalType g A.card 0) :
    HasLargeMarkedAnnuli A := by
  intro ι _ c hc hZero v hv
  exact exists_largeMarkedAnnuli_of_nonexceptional hg hex c hc hZero v hv

/-- For the actual pullback, inessential and peripheral lifts remain
inessential or peripheral. -/
theorem preservesInessentialOrPeripheralLifts_of_pullback
    (hg : HasGenus S g) (hex : ¬ IsExceptionalType g A.card 0)
    (h : PullbackHyp (A : Set S) f) :
    PreservesInessentialOrPeripheralLifts h.forward := by
  intro k β L hβ
  let M (j : ℕ) := h.pb^[j] (MarkedStructure.base S)
  have hchain : IsPullbackChain f M k := by
    intro j _
    change IsMarkedPullback f (M j) (M (j + 1))
    rw [show M (j + 1) = h.pb (M j) by simp [M, Function.iterate_succ_apply']]
    exact h.isMarkedPullback_pb _
  obtain ⟨π₀, hπ₀⟩ := exists_isHoloDiscCover_marked (M 0) hg hex
  obtain ⟨π, hπ⟩ := exists_isHoloDiscCover_marked (M k) hg hex
  let p₀ : puncturedOpens ((M 0).markImage A) :=
    ⟨π₀ 0, (LZBridge.mem_puncturedOpens_iff _ _).2 (hπ₀.not_mem 0 (by simp))⟩
  exact not_essential_or_peripheral_of_regularIterateLift_of_markedChain h.continuous h.singularValues
    h.forward hchain p₀ hπ L hβ

/-- An ordinary obstruction contradicts convergence of the marked pullback
to the fixed point of a realisation. This uses simultaneous pinching in
the finitely many disjoint obstruction classes. -/
theorem no_thurstonObstruction_of_realisation_of_large_annuli_and_attraction
    (hg : HasGenus S g) (hex : ¬ IsExceptionalType g A.card 0)
    (h : PullbackHyp (A : Set S) f) (hAnnuli : HasLargeMarkedAnnuli A)
    (hAttract : ∀ p : TeichM S A hg hex, pullbackM hg hex h p = p →
      ∀ x, Tendsto (fun n : ℕ => (pullbackM hg hex h)^[n] x) atTop (𝓝 p))
    (hR : Nonempty (HolomorphicRealisation f (A : Set S))) :
    ¬ HasThurstonObstruction h.forward := by
  classical
  obtain ⟨p, hp⟩ := (Teich.exists_fixed_iff h).2 hR
  obtain ⟨mstar, hmstar⟩ := Quotient.exists_rep p
  rintro ⟨ι, hI, hEq, c, hstable, hentry, hρ⟩
  letI : Fintype ι := hI
  letI : DecidableEq ι := hEq
  haveI : Nonempty ι := by
    by_contra! hn
    letI : IsEmpty ι := hn
    have hz : ((thurstonMatrix h.forward c).map (↑) : Matrix ι ι ℂ) = 0 := by
      ext i j
      exact isEmptyElim i
    rw [hz, spectrum.spectralRadius_zero] at hρ
    exact (not_le_of_gt zero_lt_one) hρ
  obtain ⟨l, hl, v, hv, hvne, heigen⟩ := exists_perron_vector_of_one_le_spectralRadius
    (fun _ _ => ENNReal.toReal_nonneg) hρ
  obtain ⟨i, hi⟩ : ∃ i, 0 < v i := by
    by_contra! hnone
    apply hvne
    funext i
    exact le_antisymm (hnone i) (hv i)
  let γ : SimpleClass A := Quotient.mk _ (c i)
  let C := ENNReal.ofReal (Real.exp 2) * γ.mod mstar
  have hC : C ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (γ.mod_mem_Ioo hg hex mstar).2.ne
  let d : ℝ := (C.toReal + 1) / v i
  have hd : 0 < d := div_pos (by linarith [ENNReal.toReal_nonneg (a := C)]) hi
  let w : ι → ℝ := d • v
  have hw : 0 ≤ w := fun j => mul_nonneg hd.le (hv j)
  have hiW : w i = C.toReal + 1 := div_mul_cancel₀ _ hi.ne'
  have hCw : C < ENNReal.ofReal (w i) := by
    rw [hiW]
    calc
      C = ENNReal.ofReal C.toReal := (ENNReal.ofReal_toReal hC).symm
      _ < ENNReal.ofReal (C.toReal + 1) :=
        (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < C.toReal + 1)).2 (by linarith)
  have hwEigen : (thurstonMatrix h.forward c) *ᵥ w = l • w := by
    calc
      _ = d • ((thurstonMatrix h.forward c) *ᵥ v) := Matrix.mulVec_smul _ _ _
      _ = d • (l • v) := congrArg (fun w : ι → ℝ => d • w) heigen
      _ = _ := smul_comm d l v
  obtain ⟨m, D, hD, hDis, hDmod⟩ := hAnnuli c hstable.1 (fun i j hij => hstable.2.1 i j hij) w hw
  let M (j : ℕ) := h.pb^[j] m
  let xm : TeichM S A hg hex := Quotient.mk (MarkedStructure.setoid S (A : Set S)) m
  have hMk (j : ℕ) : (pullbackM hg hex h)^[j] xm =
      (Quotient.mk (MarkedStructure.setoid S (A : Set S)) (M j) : TeichM S A hg hex) := by
    induction j with
    | zero => rfl
    | succ j ih =>
        rw [Function.iterate_succ_apply', ih]
        change (Quotient.mk (MarkedStructure.setoid S (A : Set S)) (h.pb (M j)) : TeichM S A hg hex) = _
        simp only [M, Function.iterate_succ_apply']
  have hLim := hAttract p hp xm
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hLim 1 zero_lt_one
  let k := max N 1
  have hk : 0 < k := zero_lt_one.trans_le (le_max_right _ _)
  have hdMk : MarkedStructure.teichDist (A : Set S) (M k) mstar < 1 := by
    have hnear := hN k (le_max_left _ _)
    rw [hMk k, ← hmstar] at hnear
    exact hnear
  have hub : γ.mod (M k) ≤ C :=
    (γ.mod_le_exp_teichDist (M k) mstar).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.2 (by linarith))) le_rfl)
  have hchain : IsPullbackChain f M k := by
    intro j _
    change IsMarkedPullback f (M j) (M (j + 1))
    rw [show M (j + 1) = h.pb (M j) by simp [M, Function.iterate_succ_apply']]
    exact h.isMarkedPullback_pb _
  obtain ⟨π₀, hπ₀⟩ := exists_isHoloDiscCover_marked (M 0) hg hex
  obtain ⟨π, hπ⟩ := exists_isHoloDiscCover_marked (M k) hg hex
  let p₀ : puncturedOpens ((M 0).markImage A) :=
    ⟨π₀ 0, (LZBridge.mem_puncturedOpens_iff _ _).2 (hπ₀.not_mem 0 (by simp))⟩
  have hlow := perron_weight_le_markedMod_mul_of_annuli h.continuous h.singularValues h.forward c
    hstable (preservesInessentialOrPeripheralLifts_of_pullback hg hex h) hentry hl hw hwEigen
    hk hchain p₀ hπ D hD hDis (N := 1) (fun j => (hDmod j).trans_eq (mul_one _).symm) i
  have hscale : w i ≤ l ^ k * w i := by
    have hpow : 1 ≤ l ^ k := one_le_pow₀ hl
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hpow (hw i)
  exact hCw.not_ge ((ENNReal.ofReal_le_ofReal hscale).trans
    ((by simpa only [mul_one] using hlow : _ ≤ γ.mod (M k)).trans hub))

/-- An ordinary obstruction contradicts attraction to a fixed point.
The input is the ability to realise arbitrarily large initial annuli
in the finitely many disjoint curve classes. -/
theorem no_thurstonObstruction_of_realisation_of_large_annuli
    (hg : HasGenus S g) (hex : ¬ IsExceptionalType g A.card 0)
    (h : PullbackHyp (A : Set S) f) {x₀ y : S} (hy : y ∉ (A : Set S))
    (hinf : {x | x ∈ connectedComponentIn (regDomain f (A : Set S)) x₀ ∧ f.totalize x = y}.Infinite)
    (hAnnuli : HasLargeMarkedAnnuli A)
    (hR : Nonempty (HolomorphicRealisation f (A : Set S))) :
    ¬ HasThurstonObstruction h.forward := by
  have hstrict : StrictlyDecreasesDist (pullbackM hg hex h) := by
    letI : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
    have hAc := A.finite_toSet.isClosed
    exact strictlyDecreasesDist_pullback hg hex h (isOpen_regDomain h.continuous hAc).connectedComponentIn
      isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
      (hasInfiniteSheets_of_infinite_fibre f h.continuous hAc h.singularValues hy hinf)
  exact no_thurstonObstruction_of_realisation_of_large_annuli_and_attraction hg hex h hAnnuli
    (fun p hp x => hstrict.tendsto_iterate_of_fixed hp x) hR

end TeichM
end Thurston
