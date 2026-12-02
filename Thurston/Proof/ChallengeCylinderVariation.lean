module

public import Thurston.Proof.ChallengeFlatVariationLength
public import Thurston.Proof.ChallengeVerticalNorm
public import Thurston.Proof.CylinderChartSubdivisionBound
public import Thurston.Proof.CylinderFullWidthLimit
public import Thurston.Topology.MarkedCurveTransport
public import Thurston.Proof.ChallengeFoliationCoordinates
public import Thurston.Proof.FlatLocalChartSubdivision
public import Thurston.Levy.ActualCapMarkedDisjointness

@[expose] public section

open Set Function Filter Topology TopologicalSpace MeasureTheory Thurston LiZhongQC TauCeti
open scoped Manifold ContDiff ENNReal NNReal Interval

noncomputable section
namespace TranscendentalThurston

universe u
variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S}

/-- Every smooth representative measures at least the cylinder width
times its geometric intersection with the cylinder core. -/
theorem cylinder_width_mul_intersection_le_of_flatVariations
    (m : MarkedStructure S) (q : puncturedOpens (m.markImage A) → ℂ → ℂ)
    (hq : IsHolQuadDiff q) (D : FlatCylChart q) (α c : CurveRep A)
    (height : ℝ) (ha : height ∈ Ioo 0 D.w)
    (hα : ∀ s : ℝ, m.puncturedMarking A (α.loop (Circle.exp (2 * Real.pi * s))) =
      D.F (((D.ℓ : ℂ) * (s : ℂ)) + (height : ℂ) * Complex.I))
    (h v : ℝ)
    (hVar : HasFlatVariations surfacePredicates (publicMarkedStructure m) (A : Set S)
      (ambientDifferential (X := m.carrier) (puncturedOpens (m.markImage A)) q)
      ((curveClassEquiv A).symm (Quotient.mk _ c)) h v) :
    ENNReal.ofReal D.w * (loopInt α.loop c.loop : ℝ≥0∞) ≤ ENNReal.ofReal h := by
  classical
  let V := puncturedOpens (m.markImage A)
  obtain ⟨γ, δ, hγ, hClass, hδ, n, τ, a, p, b, hτ, h₀, h₁, hPiece, hh, -⟩ := hVar
  letI : ChartedSpace ℂ V := inferInstanceAs (ChartedSpace ℂ (puncturedOpens (m.markImage A)))
  letI : IsManifold 𝓘(ℂ) ω V := inferInstanceAs (IsManifold 𝓘(ℂ) ω (puncturedOpens (m.markImage A)))
  let mark : C(puncturedOpens A, V) := m.puncturedMarking A
  let β : C(Circle, V) := mark.comp δ
  let a' : Fin n → m.carrier := a
  let e (i : Fin n) := (chartAt ℂ (a' i)).subtypeRestr (show Nonempty V from inferInstance)
  let ζ := β.toBasedLoop
  have heω (i : Fin n) : e i ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω V :=
    StructureGroupoid.subtypeRestr_mem_maximalAtlas (ChartedSpace.chart_mem_atlas (a' i)) _
  have he (i : Fin n) : e i ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 V :=
    IsManifold.maximalAtlas_subset_of_le (by simp) (heω i)
  have hC (i : Fin n) : ∀ s ∈ Icc (τ i.castSucc) (τ i.succ),
      ζ.extend s ∈ (e i).source ∧ p i s = e i (ζ.extend s) ∧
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
    have hRead : ζ.extend s = β z := by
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
    · change ζ.extend s = (e i).symm (p i s)
      rw [(hC i s hs).2.1, (e i).left_inv (hC i s hs).1]
  have hβ : UnorientedHomotopic β ((m.puncturedMarking A : C(_, _)).comp c.loop) := by
    have hEq : Quotient.mk _ (toNativeCurve A ⟨γ, hγ⟩) = (Quotient.mk _ c : SimpleClass A) := by
      have h := congrArg (curveClassEquiv A) hClass
      exact h.trans ((curveClassEquiv A).apply_symm_apply _)
    have hG : UnorientedHomotopic γ c.loop := Quotient.exact hEq
    exact (UnorientedHomotopic.trans hδ hG).comp_target mark
  have hCore : D.levelCore height ha = ((m.puncturedMarking A : C(_, _)).comp α.loop) := by
    apply ContinuousMap.ext
    intro w
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective w
    let s := θ / (2 * Real.pi)
    have hs : 2 * Real.pi * s = θ := by
      dsimp only [s]
      field_simp
    rw [← hs]
    change D.levelCore height ha (Circle.exp (2 * Real.pi * s)) =
      m.puncturedMarking A (α.loop (Circle.exp (2 * Real.pi * s)))
    rw [D.levelCore_apply_exp ha s, hα s]
  have hInt : loopInt (D.levelCore height ha) β = loopInt α.loop c.loop := by
    rw [hCore, loopInt_congr (UnorientedHomotopic.refl _) hβ, loopInt_comp_homeomorph]
  rw [← hInt, hh]
  apply full_width_mul_le_of_interior_bands D.hw
  intro u v hu hv
  exact D.height_band_mul_loopInt_le_of_chart_subdivision hq β ha hu hv τ hτ h₀ h₁ e heω
    (fun i => ambientDifferential V q (a' i))
    (fun i => ambientDifferential_covariant_of_subtypeRestr V q hq (a' i))
    p b (fun i => ⟨(hSmooth i).1, (hPiece i).2.1, (hSmooth i).2.1, (hSmooth i).2.2,
      fun s hs => (hC i s hs).2.2⟩)

/-- A horizontal variation is nonnegative by its integral definition. -/
theorem HasFlatVariations.horizontal_nonneg
    {P : SurfacePredicates.{u}} {m : MarkedSurface P S} {B : Set S}
    {q : m.surface.carrier → ℂ → ℂ} {c : CurveClass P B} {h v : ℝ}
    (hV : HasFlatVariations P m B q c h v) : 0 ≤ h := by
  obtain ⟨-, -, -, -, -, n, τ, -, p, b, hτ, -, -, -, hE, -⟩ := hV
  rw [hE]
  exact Finset.sum_nonneg fun i _ => intervalIntegral.integral_nonneg
    (hτ (Fin.castSucc_lt_succ (i := i))).le (fun _ _ => abs_nonneg _)

/-- Taking the infimum of variations gives the weighted cylinder
lower bound for the foliation represented by the differential. -/
theorem cylinder_width_mul_weighted_le_height
    [SecondCountableTopology S]
    (m : MarkedStructure S) (q : puncturedOpens (m.markImage A) → ℂ → ℂ)
    (hq : IsHolQuadDiff q) (hFin : quadDiffNorm q ≠ ⊤)
    (hSim : HasSimultaneousHeightApproximation surfacePredicates (A : Set S) (publicMarkedStructure m))
    (G : SimpleClass A → ℝ≥0∞)
    (hHeight : ∀ c : CurveRep A, G (Quotient.mk _ c) = ENNReal.ofReal
      (sInf {h : ℝ | ∃ v, HasFlatVariations surfacePredicates (publicMarkedStructure m) (A : Set S)
        (ambientDifferential (X := m.carrier) (puncturedOpens (m.markImage A)) q)
        ((curveClassEquiv A).symm (Quotient.mk _ c)) h v}))
    (D : FlatCylChart q) (α : CurveRep A)
    (height : ℝ) (ha : height ∈ Ioo 0 D.w)
    (hα : ∀ s : ℝ, m.puncturedMarking A (α.loop (Circle.exp (2 * Real.pi * s))) =
      D.F (((D.ℓ : ℂ) * (s : ℂ)) + (height : ℂ) * Complex.I)) (β : SimpleClass A) :
    ENNReal.ofReal D.w * Thurston.weightedCurve A 1 (Quotient.mk _ α) β ≤ G β := by
  induction β using Quotient.inductionOn with
  | h c =>
    let Q := toPublicMarkedDifferential m q hq hFin
    let β := (curveClassEquiv A).symm (Quotient.mk _ c)
    let H : Set ℝ := {h | ∃ v, HasFlatVariations surfacePredicates (publicMarkedStructure m) (A : Set S)
      Q.1 β h v}
    let L := ENNReal.ofReal D.w * (loopInt α.loop c.loop : ℝ≥0∞)
    have hRealise : ∀ h ∈ H, L ≤ ENNReal.ofReal h := by
      intro h hh
      obtain ⟨v, hv⟩ := hh
      exact cylinder_width_mul_intersection_le_of_flatVariations m q hq D α c height ha hα h v hv
    obtain ⟨h, v, hv, -, -⟩ := hSim Q β 1 zero_lt_one
    have hh : h ∈ H := ⟨v, hv⟩
    have hL : L ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hRealise h hh)
    have hBound : L.toReal ≤ sInf H := by
      apply le_csInf ⟨h, hh⟩
      intro w hw
      obtain ⟨w', hw'⟩ := hw
      have hW := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hRealise w ⟨w', hw'⟩)
      rwa [ENNReal.toReal_ofReal hw'.horizontal_nonneg] at hW
    rw [hHeight]
    change ENNReal.ofReal D.w * (1 * (loopInt α.loop c.loop : ℝ≥0∞)) ≤ ENNReal.ofReal (sInf H)
    rw [one_mul]
    exact (ENNReal.ofReal_toReal hL).symm.trans_le (ENNReal.ofReal_le_ofReal hBound)

end TranscendentalThurston

