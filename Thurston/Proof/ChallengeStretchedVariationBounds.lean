module

public import Thurston.Proof.ChallengeMarkedDirectionAssembly
public import Thurston.Proof.ChallengeFlatQuarterTurn
public import Thurston.Proof.TeichRayPathAC
public import Thurston.Proof.PreferredTransverseSpeeds

@[expose] public section

open Set Function Filter Topology TopologicalSpace MeasureTheory Thurston LiZhongQC TauCeti
open scoped ENNReal NNReal Manifold ContDiff Interval unitInterval

noncomputable section
namespace TranscendentalThurston

universe u
variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S}

local notation "P" => surfacePredicates

theorem ambientDifferential_neg {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (V : Opens X) [Nonempty V] (q : V → ℂ → ℂ) :
    ambientDifferential V (-q) = -ambientDifferential V q := by
  funext a z
  by_cases hz : z ∈ differentialChartDomain V a
  · simp only [ambientDifferential, indicator_of_mem hz, pbQD, Pi.neg_apply, neg_mul]
  · simp only [ambientDifferential, indicator_of_notMem hz, Pi.neg_apply, neg_zero]

/-- The integral of a nonnegative absolute variation with a constant
factor agrees with the corresponding nonnegative integral. -/
private theorem ofReal_mul_integral_eq_lintegral {f : ℝ → ℝ} {a b k : ℝ}
    (hab : a ≤ b) (hf : IntervalIntegrable f volume a b) (h₀ : ∀ s, 0 ≤ f s) (hk : 0 ≤ k) :
    ENNReal.ofReal k * ENNReal.ofReal (∫ s in a..b, f s) =
      ∫⁻ s in Ioc a b, ENNReal.ofReal (k * f s) := by
  rw [intervalIntegral.integral_of_le hab, ofReal_integral_eq_lintegral_ofReal hf.1
    (Eventually.of_forall h₀), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp_rw [ENNReal.ofReal_mul hk]

set_option maxHeartbeats 2200000 in
/-- Each piecewise smooth representative on the initial surface gives
arbitrarily close upper bounds for the two target variations. -/
theorem exists_stretched_flatVariations_bounds
    (m₀ m : MarkedStructure S)
    {q : puncturedOpens (m₀.markImage A) → ℂ → ℂ}
    {r : puncturedOpens (m.markImage A) → ℂ → ℂ}
    {t : ℝ} (ht : 0 ≤ t)
    (hT : IsTeichmullerMap ((m₀.puncturedMarking A).symm.trans (m.puncturedMarking A)) q r
      (teichRayParameter t))
    (c : CurveRep A) {h v : ℝ}
    (hVar : HasFlatVariations P (publicMarkedStructure m₀) (A : Set S)
      (ambientDifferential (X := m₀.carrier) (puncturedOpens (m₀.markImage A)) q)
      ((curveClassEquiv A).symm (Quotient.mk _ c)) h v)
    {ε : ℝ} (hε : 0 < ε) :
    let Q := ambientDifferential (X := m.carrier) (puncturedOpens (m.markImage A)) (((Real.exp (-(2 * t))) : ℂ) • r)
    (∃ h' v', HasFlatVariations P (publicMarkedStructure m) (A : Set S) Q
      ((curveClassEquiv A).symm (Quotient.mk _ c)) h' v' ∧ h' ≤ Real.exp t * h + ε) ∧
    (∃ h' v', HasFlatVariations P (publicMarkedStructure m) (A : Set S) Q
      ((curveClassEquiv A).symm (Quotient.mk _ c)) h' v' ∧ v' ≤ Real.exp (-t) * v + ε) := by
  dsimp only
  classical
  let V := puncturedOpens (m₀.markImage A)
  let W := puncturedOpens (m.markImage A)
  let f := (m₀.puncturedMarking A).symm.trans (m.puncturedMarking A)
  let rN : W → ℂ → ℂ := ((Real.exp (-(2 * t))) : ℂ) • r
  have hR : IsHolQuadDiff rN := (holQuadDiffSubmodule W).smul_mem _ hT.terminal
  have hRn : IsHolQuadDiff (-rN) := (holQuadDiffSubmodule W).neg_mem hR
  obtain ⟨γ, δ, hγ, hClass, hδ, n, τ, a, p, b, hτ, h₀, h₁, hPiece, hh, hv⟩ := hVar
  let mark : C(puncturedOpens A, V) := m₀.puncturedMarking A
  let β : C(Circle, V) := mark.comp δ
  let ζ := β.toBasedLoop
  let Γ := ζ.extend
  let Γ' : ℝ → W := f ∘ Γ
  let a' : Fin n → m₀.carrier := a
  let e (i : Fin n) := (chartAt ℂ (a' i)).subtypeRestr (show Nonempty V from inferInstance)
  have heω (i : Fin n) : e i ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω V :=
    StructureGroupoid.subtypeRestr_mem_maximalAtlas (ChartedSpace.chart_mem_atlas (a' i)) _
  have he (i : Fin n) : e i ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 V :=
    IsManifold.maximalAtlas_subset_of_le (by simp) (heω i)
  have hC (i : Fin n) : ∀ s ∈ Icc (τ i.castSucc) (τ i.succ),
      Γ s ∈ (e i).source ∧ p i s = e i (Γ s) ∧
        b i s ^ 2 = ambientDifferential V q (a i) (p i s) := by
    intro s hs
    have hs' : s ∈ Icc (0 : ℝ) 1 :=
      ⟨h₀ ▸ (hτ.monotone (Fin.zero_le i.castSucc)).trans hs.1,
        h₁ ▸ hs.2.trans (hτ.monotone (Fin.le_last i.succ))⟩
    obtain ⟨z, hz, hSrc, hP, hR⟩ := (hPiece i).2.2 s hs
    have hZ : unitToCircle ⟨s, hs'⟩ = z := by
      apply Subtype.ext
      rw [unitToCircle_apply, hz]
      simp only [Circle.coe_exp, Complex.ofReal_mul, Complex.ofReal_ofNat]
      ring_nf
    have hRead : Γ s = β z := by
      change ζ.extend s = β z
      rw [show s = ((⟨s, hs'⟩ : unitInterval) : ℝ) from rfl, Path.extend_extends',
        ContinuousMap.toBasedLoop_apply, hZ]
    rw [hRead]
    refine ⟨?_, hP, hR⟩
    change β z ∈ ((chartAt ℂ (a' i)).subtypeRestr _).source
    rw [OpenPartialHomeomorph.subtypeRestr_source]
    exact hSrc
  have hSmooth (i : Fin n) : let J := Icc (τ i.castSucc) (τ i.succ)
      ContDiffOn ℝ 1 (p i) J ∧ MapsTo (p i) J (e i).target ∧
        EqOn ζ.extend ((e i).symm ∘ p i) J := by
    refine ⟨(hPiece i).1, fun s hs => ?_, fun s hs => ?_⟩
    · rw [(hC i s hs).2.1]
      exact (e i).map_source (hC i s hs).1
    · change Γ s = (e i).symm (p i s)
      rw [(hC i s hs).2.1, (e i).left_inv (hC i s hs).1]
  have hΓ : Continuous Γ := ζ.continuous_extend
  have hΓ' : Continuous Γ' := f.continuous.comp hΓ
  have hAC := locallyAC_of_comp_teichmuller hT hΓ
    (exists_lipschitzOnWith_path_extend_of_pieces ζ τ h₀ h₁ hτ.monotone e he p hSmooth)
  let β' : C(Circle, W) := (f : C(_, _)).comp β
  have hClass' : UnorientedHomotopic β' ((m.puncturedMarking A : C(_, _)).comp c.loop) := by
    have hEq : Quotient.mk _ (toNativeCurve A ⟨γ, hγ⟩) = (Quotient.mk _ c : SimpleClass A) :=
      (congrArg (curveClassEquiv A) hClass).trans ((curveClassEquiv A).apply_symm_apply _)
    have hSame : UnorientedHomotopic (δ : C(Circle, puncturedOpens A)) c.loop :=
      UnorientedHomotopic.trans hδ (Quotient.exact hEq)
    have hC' := hSame.comp_target (m.puncturedMarking A : C(puncturedOpens A, W))
    have hβ' : β' = (m.puncturedMarking A : C(puncturedOpens A, W)).comp δ := by
      apply ContinuousMap.ext
      intro z
      exact congrArg (m.puncturedMarking A) ((m₀.puncturedMarking A).symm_apply_apply (δ z))
    rw [hβ']
    exact hC'
  have hParam (s : I) : β' (Circle.exp (2 * Real.pi * s)) = Γ' ((1 - 0) * (s : ℝ) + 0) := by
    rw [sub_zero, one_mul, add_zero]
    change f (β (Circle.exp (2 * Real.pi * s))) = f (ζ.extend s)
    rw [Path.extend_extends', ContinuousMap.toBasedLoop_apply, unitToCircle_apply]
  let L (q : W → ℂ → ℂ) (s : ℝ) := ENNReal.ofReal (transverseSpeed (q (Γ' s) (chartAt ℂ (Γ' s) (Γ' s)))
    (deriv (fun w => chartAt ℂ (Γ' s) (Γ' w)) s))
  have hPoint (i : Fin n) {s : ℝ} (hs : s ∈ Ioo (τ i.castSucc) (τ i.succ)) :
      L rN s = ENNReal.ofReal (Real.exp t * |(b i s * deriv (p i) s).re|) ∧
      L (-rN) s = ENNReal.ofReal (Real.exp (-t) * |(b i s * deriv (p i) s).im|) := by
    have hJ := isOpen_Ioo.mem_nhds hs
    have hI : Icc (τ i.castSucc) (τ i.succ) ∈ 𝓝 s := Filter.mem_of_superset hJ Ioo_subset_Icc_self
    have hp := (((hPiece i).1).contDiffAt hI).differentiableAt_one
    have hS := preferredSpeeds_of_covariant_chart (heω i) (ambientDifferential V q (a i))
      (ambientDifferential_covariant_of_subtypeRestr V q hT.initial (a i)) (p i) hp
      (by filter_upwards [hI] with w hw; exact (hC i w hw).1)
      (by filter_upwards [hI] with w hw; exact (hC i w hw).2.1) (b i s)
      (hC i s (Ioo_subset_Icc_self hs)).2.2
    have hScale := transverseSpeeds_along_teichmuller_ray ht hT hΓ.continuousAt hS.1
    exact ⟨congrArg ENNReal.ofReal (hScale.1.trans (congrArg (Real.exp t * ·) hS.2.1)),
      congrArg ENNReal.ofReal (hScale.2.trans (congrArg (Real.exp (-t) * ·) hS.2.2))⟩
  have hP (sgn : Bool) :
      (∫⁻ s in Ioc 0 1, L (if sgn then rN else -rN) s) =
        ENNReal.ofReal (if sgn then Real.exp t * h else Real.exp (-t) * v) := by
    let F (i : Fin n) (s : ℝ) := if sgn then |(b i s * deriv (p i) s).re| else
      |(b i s * deriv (p i) s).im|
    let k := if sgn then Real.exp t else Real.exp (-t)
    have hk : 0 ≤ k := by cases sgn <;> exact Real.exp_nonneg _
    have hI (i : Fin n) :
        (∫⁻ s in Ioc (τ i.castSucc) (τ i.succ), L (if sgn then rN else -rN) s) =
          ENNReal.ofReal k * ENNReal.ofReal (∫ s in τ i.castSucc..τ i.succ, F i s) := by
      have hlt := hτ (Fin.castSucc_lt_succ (i := i))
      have hInt : IntervalIntegrable (F i) volume (τ i.castSucc) (τ i.succ) := by
        cases sgn
        · exact intervalIntegrable_flat_variation _ _ hlt (hPiece i).1 (hPiece i).2.1 _ Complex.continuous_im
        · exact intervalIntegrable_flat_variation _ _ hlt (hPiece i).1 (hPiece i).2.1 _ Complex.continuous_re
      rw [ofReal_mul_integral_eq_lintegral hlt.le hInt (fun _ => by cases sgn <;> exact abs_nonneg _) hk]
      simp_rw [← setLIntegral_congr Ioo_ae_eq_Ioc]
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro s hs
      cases sgn
      · exact (hPoint i hs).2
      · exact (hPoint i hs).1
    have hJ := sum_setLIntegral_subdivision (f := L (if sgn then rN else -rN)) τ hτ.monotone
    rw [h₀, h₁] at hJ
    rw [← hJ]
    simp_rw [hI, ← Finset.mul_sum]
    rw [← ENNReal.ofReal_sum_of_nonneg
      (fun i _ => intervalIntegral.integral_nonneg (hτ (Fin.castSucc_lt_succ (i := i))).le
        (fun _ _ => by cases sgn <;> exact abs_nonneg _)), ← ENNReal.ofReal_mul hk]
    cases sgn
    · rw [hv]
      rfl
    · rw [hh]
      rfl
  have hClassical (w : W → ℂ → ℂ) (hw : IsHolQuadDiff w) :
      IsHolomorphicDifferential 2 (m.marking '' (A : Set S))ᶜ (ambientDifferential (X := m.carrier) W w) := by
    rw [← puncturedMarkingCarrier m]
    exact isHolomorphicDifferential_ambient W hw
  have hApprox (w : W → ℂ → ℂ) (hw : IsHolQuadDiff w) :
      ∃ H V, HasFlatVariations P (publicMarkedStructure m) (A : Set S) (ambientDifferential (X := m.carrier) W w)
        ((curveClassEquiv A).symm (Quotient.mk _ c)) H V ∧ ENNReal.ofReal H ≤
          (∫⁻ s in Ioc 0 1, L w s) + ENNReal.ofReal ε := by
    obtain ⟨H, V, hVar', hL⟩ := exists_flatVariations_le_transverseLength m _ (hClassical w hw) c
      Γ' hΓ' β' hClass' zero_lt_one hParam hAC hε
    rw [restrict_ambientDifferential W hw] at hL
    exact ⟨H, V, hVar', hL⟩
  obtain ⟨h', v', hVar', hB⟩ := hApprox rN hR
  obtain ⟨v'', h'', hVar'', hB'⟩ := hApprox (-rN) hRn
  have hH : 0 ≤ h := by
    rw [hh]
    exact Finset.sum_nonneg fun i _ =>
      intervalIntegral.integral_nonneg (hτ (Fin.castSucc_lt_succ (i := i))).le (fun _ _ => abs_nonneg _)
  have hV : 0 ≤ v := by
    rw [hv]
    exact Finset.sum_nonneg fun i _ =>
      intervalIntegral.integral_nonneg (hτ (Fin.castSucc_lt_succ (i := i))).le (fun _ _ => abs_nonneg _)
  have hBound (x y : ℝ) (hy : 0 ≤ y) (hxy : ENNReal.ofReal x ≤ ENNReal.ofReal y + ENNReal.ofReal ε) :
      x ≤ y + ε := by
    rw [← ENNReal.ofReal_add hy hε.le] at hxy
    exact ENNReal.ofReal_le_ofReal_iff (add_nonneg hy hε.le) |>.1 hxy
  have hB₁ := hP true
  have hB₂ := hP false
  simp only [ite_true] at hB₁
  simp only [Bool.false_eq_true, ite_false] at hB₂
  rw [hB₁] at hB
  rw [hB₂] at hB'
  have hVar₂ : HasFlatVariations P (publicMarkedStructure m) (A : Set S)
      (ambientDifferential (X := m.carrier) W rN) ((curveClassEquiv A).symm (Quotient.mk _ c)) h'' v'' := by
    have hNeg := congrArg Neg.neg (ambientDifferential_neg W rN)
    have he : -ambientDifferential (X := m.carrier) W (-rN) =
        ambientDifferential (X := m.carrier) W rN := hNeg.trans (neg_neg _)
    exact Eq.mp (congrArg (fun Q => HasFlatVariations P (publicMarkedStructure m) (A : Set S) Q
      ((curveClassEquiv A).symm (Quotient.mk _ c)) h'' v'') he) hVar''.neg
  exact ⟨⟨h', v', hVar', hBound _ _ (mul_nonneg (Real.exp_nonneg _) hH) hB⟩,
    ⟨h'', v'', hVar₂, hBound _ _ (mul_nonneg (Real.exp_nonneg _) hV) hB'⟩⟩

end TranscendentalThurston