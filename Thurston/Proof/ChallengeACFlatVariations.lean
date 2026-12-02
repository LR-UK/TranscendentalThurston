module

public import Thurston.Proof.ChallengeDirectionFoliations
public import Thurston.Analysis.TransversePathIntegral
public import Thurston.Analysis.IntervalSquareRoot
public import Thurston.Topology.RectangularLoopHomotopy

@[expose] public section

open Set Function Filter Topology TopologicalSpace MeasureTheory Thurston LiZhongQC TauCeti
open scoped ENNReal NNReal Manifold ContDiff Interval unitInterval

noncomputable section
namespace TranscendentalThurston

universe u
variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S}

set_option maxHeartbeats 1200000 in
/-- A locally absolutely continuous loop in a marked class can be
smoothed, with arbitrarily small increase in its horizontal variation. -/
theorem exists_flatVariations_le_transverseLength
    (m : MarkedStructure S) (q : m.carrier → ℂ → ℂ)
    (hq : IsHolomorphicDifferential 2 (m.marking '' (A : Set S))ᶜ q) (c : CurveRep A)
    (Γ : ℝ → puncturedOpens (m.markImage A)) (hΓ : Continuous Γ)
    (γ : C(Circle, puncturedOpens (m.markImage A)))
    (hClass : UnorientedHomotopic γ ((m.puncturedMarking A : C(_, _)).comp c.loop))
    {a b : ℝ} (hab : a < b)
    (hPar : ∀ u : I, γ (Circle.exp (2 * Real.pi * u)) = Γ ((b - a) * u + a))
    (hLocal : ∀ s : ℝ, ∃ (x : puncturedOpens (m.markImage A)) (u v : ℝ), u < s ∧ s < v ∧
      MapsTo Γ (Icc u v) (chartAt ℂ x).source ∧
      AbsolutelyContinuousOnInterval (chartAt ℂ x ∘ Γ) u v)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h v, HasFlatVariations surfacePredicates (publicMarkedStructure m) (A : Set S) q
        ((curveClassEquiv A).symm (Quotient.mk _ c)) h v ∧
      ENNReal.ofReal h ≤
        (∫⁻ s in Ioc a b, ENNReal.ofReal
          (transverseSpeed (restrictDifferential (puncturedOpens (m.markImage A)) q
              (Γ s) (chartAt ℂ (Γ s) (Γ s))) (deriv (fun t => chartAt ℂ (Γ s) (Γ t)) s))) +
          ENNReal.ofReal ε := by
  let V := puncturedOpens (m.markImage A)
  let e := m.puncturedMarking A
  let qV := restrictDifferential V q
  have hqV : IsHolQuadDiff qV :=
    isHolQuadDiff_restrictDifferential V (by simpa only [V, puncturedMarkingCarrier m] using hq)
  obtain ⟨n, τ, x, Q, H, h₀, h₁, hτ, hH, hStart, hEnd, hParts, hBound⟩ :=
    exists_smooth_surface_path_transverse_bound hqV hΓ hab hε hLocal
  have hClose : Γ a = Γ b := by
    have hL := hPar 0
    have hR := hPar 1
    simp [Circle.exp_two_pi] at hL hR
    exact hL.symm.trans hR
  obtain ⟨α, β, hHom, hParam⟩ := exists_circleHomotopy_of_fixed_rectangle hab.le hH (Γ a)
    (fun t ht => ⟨(hEnd t ht).1, (hEnd t ht).2.trans hClose.symm⟩)
  have hPos : 0 < b - a := sub_pos.2 hab
  let g (s : ℝ) := (b - a) * s + a
  let τ' (i : Fin (n + 1)) := (τ i - a) / (b - a)
  have hτ' : StrictMono τ' := fun _ _ hij =>
    (div_lt_div_iff_of_pos_right hPos).2 (sub_lt_sub_right (hτ hij) a)
  have h₀' : τ' 0 = 0 := by simp [τ', h₀]
  have h₁' : τ' (Fin.last n) = 1 := by simp [τ', h₁, hPos.ne']
  have hgτ (i : Fin (n + 1)) : g (τ' i) = τ i := by
    dsimp [g, τ']
    field_simp
    ring
  have hg : Monotone g := fun _ _ h => add_le_add_left (mul_le_mul_of_nonneg_left h hPos.le) _
  have hRange (i : Fin n) {s : ℝ} (hs : s ∈ Icc (τ' i.castSucc) (τ' i.succ)) :
      g s ∈ Icc (τ i.castSucc) (τ i.succ) :=
    ⟨hgτ i.castSucc ▸ hg hs.1, hgτ i.succ ▸ hg hs.2⟩
  have hα : α = γ := by
    apply ContinuousMap.ext
    intro w
    obtain ⟨s, rfl⟩ := TauCeti.unitToCircle_surjective w
    rw [TauCeti.unitToCircle_apply]
    have hs : g s ∈ Icc a b := by
      have hg0 : g 0 = a := by simp [g]
      have hg1 : g 1 = b := by simp [g]
      exact ⟨hg0 ▸ hg s.2.1, hg1 ▸ hg s.2.2⟩
    exact ((hParam s).1.trans (hStart _ hs)).trans (hPar s).symm
  let δ : C(Circle, puncturedOpens A) := (e.symm : C(_, _)).comp β
  have hδ : UnorientedHomotopic δ c.loop := by
    have hc := (show UnorientedHomotopic β γ from Or.inl (hα ▸ hHom.symm)).trans hClass
    have hc' := hc.comp_target (e.symm : C(V, puncturedOpens A))
    convert hc' using 1
    apply ContinuousMap.ext
    intro s
    exact (e.symm_apply_apply (c.loop s)).symm
  let p (i : Fin n) (s : ℝ) := Q i (g s)
  have hp (i : Fin n) : ContDiff ℝ 1 (p i) := (hParts i).1.comp (by dsimp [g]; fun_prop)
  have hCoef (i : Fin n) : ContinuousOn (fun s => qV (x i) (Q i s))
      (Icc (τ i.castSucc) (τ i.succ)) :=
    (hqV.2 (x i)).continuousOn.comp (hParts i).1.continuous.continuousOn (hParts i).2.1
  choose B hB hBQ using fun i : Fin n =>
    exists_continuousOn_square_root_Icc
      (hτ.monotone (Fin.castSucc_le_succ (i := i))) (hCoef i)
  let B' (i : Fin n) (s : ℝ) := B i (g s)
  let totalH := ∑ i : Fin n, ∫ s in τ i.castSucc..τ i.succ,
    |(B i s * deriv (Q i) s).re|
  let totalV := ∑ i : Fin n, ∫ s in τ' i.castSucc..τ' i.succ,
    |(B' i s * deriv (p i) s).im|
  have hE : surfacePredicates.essentialCurve c.loop := (fromNativeCurve A c).2
  refine ⟨totalH, totalV, ⟨c.loop, δ, hE, ?_, hδ, n, τ', (fun i => (x i : m.carrier)), p, B',
    hτ', h₀', h₁', ?_, ?_, rfl⟩, ?_⟩
  · apply (curveClassEquiv A).injective
    exact ((curveClassEquiv A).apply_symm_apply (Quotient.mk _ c)).symm
  · intro i
    refine ⟨(hp i).contDiffOn, (hB i).comp (by dsimp [g]; fun_prop) (fun _ hs => hRange i hs), ?_⟩
    intro s hs
    have hs' : s ∈ Icc (0 : ℝ) 1 :=
      ⟨h₀' ▸ (hτ'.monotone (Fin.zero_le i.castSucc)).trans hs.1,
        h₁' ▸ hs.2.trans (hτ'.monotone (Fin.le_last i.succ))⟩
    let U : I := ⟨s, hs'⟩
    let z := TauCeti.unitToCircle U
    have hZ : z = Circle.exp (2 * Real.pi * U) := TauCeti.unitToCircle_apply U
    have ht := (hParts i).2.1 (hRange i hs)
    have hβ : β z = (chartAt ℂ (x i)).symm (p i s) :=
      ((congrArg β hZ).trans (hParam U).2).trans ((hParts i).2.2 (hRange i hs))
    have hRead : e (δ z) = β z := e.apply_symm_apply _
    have hSrc : e (δ z) ∈ (chartAt ℂ (x i)).source := by
      rw [hRead, hβ]
      exact (chartAt ℂ (x i)).map_target ht
    have hP : chartAt ℂ (x i) (e (δ z)) = p i s := by
      rw [hRead, hβ]
      exact (chartAt ℂ (x i)).right_inv ht
    have hChart := s32w_opens_chart_facts V (x i)
    refine ⟨z, ?_, ?_, ?_, ?_⟩
    · rw [hZ, Circle.coe_exp]
      dsimp only [U]
      push_cast
      ring_nf
    · rw [hChart.2.2] at hSrc
      exact hSrc
    · rw [hChart.2.1] at hP
      exact hP.symm
    · exact (hBQ i (g s) (hRange i hs)).trans (indicator_of_mem ht _)
  · change totalH = _
    apply Finset.sum_congr rfl
    intro i _
    have h := integral_abs_component_reparam Complex.reCLM (Q i) (B i) hPos a
      (τ' i.castSucc) (τ' i.succ)
    have hE₁ := hgτ i.castSucc
    have hE₂ := hgτ i.succ
    dsimp only [g] at hE₁ hE₂
    rw [hE₁, hE₂] at h
    exact h.symm
  · refine hBound.trans' (le_of_eq ?_)
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le (hτ.monotone (Fin.castSucc_le_succ (i := i)))] at hs
    rw [← hBQ i s hs, transverseSpeed_of_sq]

end TranscendentalThurston