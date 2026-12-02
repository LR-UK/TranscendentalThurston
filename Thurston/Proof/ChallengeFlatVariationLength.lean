module

public import Thurston.Proof.ChallengeFlatPieceChart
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

/-- One public piecewise smooth loop gives a native collar-regular
representative with intrinsic flat length bounded by its two variations. -/
theorem exists_regular_length_le_of_flatVariations
    (m : MarkedStructure S) (q : puncturedOpens (m.markImage A) → ℂ → ℂ)
    (hq : IsHolQuadDiff q) (c : CurveRep A) (h v : ℝ)
    (hVar : HasFlatVariations surfacePredicates (publicMarkedStructure m) (A : Set S)
      (ambientDifferential (X := m.carrier) (puncturedOpens (m.markImage A)) q)
      ((curveClassEquiv A).symm (Quotient.mk _ c)) h v)
    (d : OpenPartialHomeomorph (puncturedOpens (m.markImage A)) ℂ)
    (hd : d ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (puncturedOpens (m.markImage A)))
    (r R : ℝ) (hBand : Metric.closedBall (0 : ℂ) R \ Metric.ball 0 r ⊆ d.target) :
    ∃ β : C(Circle, puncturedOpens (m.markImage A)),
      IsRegularOnCapCollar d r R β ∧
      UnorientedHomotopic β ((m.puncturedMarking A : C(_, _)).comp c.loop) ∧
      phiLengthPath q β.toBasedLoop ≤ ENNReal.ofReal (h + v) := by
  classical
  let V := puncturedOpens (m.markImage A)
  obtain ⟨γ, δ, hγ, hClass, hδ, n, τ, a, p, b, hτ, h₀, h₁, hPiece, hh, hv⟩ := hVar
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
  refine ⟨β, ?_, ?_, ?_⟩
  · intro u w hu huw hw hs
    exact exists_lipschitzOnWith_of_piecewise_smooth_charts ζ.extend τ hτ.monotone e he p hSmooth d
      (IsManifold.maximalAtlas_subset_of_le (by simp) hd) (h₀.symm ▸ hu) (h₁.symm ▸ hw)
      (fun s hS => (cap_band_geometry_in_chart d hBand).2.2.1 (hs s hS))
  · have hEq : Quotient.mk _ (toNativeCurve A ⟨γ, hγ⟩) = (Quotient.mk _ c : SimpleClass A) := by
      have hh := congrArg (curveClassEquiv A) hClass
      exact hh.trans ((curveClassEquiv A).apply_symm_apply _)
    have hG : UnorientedHomotopic γ c.loop := Quotient.exact hEq
    exact (UnorientedHomotopic.trans hδ hG).comp_target mark
  · have hLen (i : Fin n) :
        phiLengthOn q ζ (τ i.castSucc) (τ i.succ) ≤
          ENNReal.ofReal ((∫ s in τ i.castSucc..τ i.succ, |(b i s * deriv (p i) s).re|) +
            (∫ s in τ i.castSucc..τ i.succ, |(b i s * deriv (p i) s).im|)) := by
      have hlt := hτ (Fin.castSucc_lt_succ (i := i))
      exact phiLengthOn_le_flat_variations ζ hlt.le (e i) (heω i) (ambientDifferential V q (a i))
        (ambientDifferential_covariant_of_subtypeRestr V q hq (a i)) (p i) (b i)
        (fun s hs => (hC i s hs).1) (fun s hs => (hC i s hs).2.1)
        (fun s hs => (hC i s ⟨hs.1.le, hs.2.le⟩).2.2)
        (intervalIntegrable_flat_variation _ _ hlt (hPiece i).1 (hPiece i).2.1 _ Complex.continuous_re)
        (intervalIntegrable_flat_variation _ _ hlt (hPiece i).1 (hPiece i).2.1 _ Complex.continuous_im)
        (fun u _ => exists_local_lipschitz_chart_of_piecewise_smooth ζ τ hτ.monotone e he p hSmooth
          (hτ.monotone (Fin.zero_le i.castSucc)) (hτ.monotone (Fin.le_last i.succ)) u)
    rw [hh, hv, ← Finset.sum_add_distrib, ENNReal.ofReal_sum_of_nonneg]
    · have hSum : phiLengthPath q ζ ≤ ∑ i : Fin n, phiLengthOn q ζ (τ i.castSucc) (τ i.succ) := by
        simpa only [phiLengthPath, h₀, h₁] using phiLengthOn_le_sum_subdivision q ζ τ hτ.monotone
      exact hSum.trans
        (Finset.sum_le_sum fun i _ => hLen i)
    · intro i _
      exact add_nonneg (intervalIntegral.integral_nonneg (hτ (Fin.castSucc_lt_succ (i := i))).le (fun _ _ => abs_nonneg _))
        (intervalIntegral.integral_nonneg (hτ (Fin.castSucc_lt_succ (i := i))).le (fun _ _ => abs_nonneg _))

end TranscendentalThurston

