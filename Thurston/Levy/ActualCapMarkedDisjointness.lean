module

public import Thurston.Levy.PlacedCapCrossingLength
public import Thurston.Levy.MarkedRayCapLengthBound
public import Thurston.Modulus.MarkedModulusPositivity
public import Thurston.Topology.MarkedCurveTransport

@[expose] public section

/-! # Disjointness in the original marking from ray shortening -/

open Set Filter Function Metric Topology LiZhongQC TauCeti
open scoped ContDiff Manifold ENNReal
noncomputable section
namespace Thurston

/-- The classical flat-geodesic bound with arbitrarily short detours.
The representative may be chosen regular on the fixed comparison
collar, as is needed for the flat crossing estimate. -/
def HasRegularRayLengthBound
    {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S}
    (m : MarkedStructure S) (q : puncturedOpens (m.markImage A) → ℂ → ℂ)
    (t : ℝ) (G H : SimpleClass A → ℝ≥0∞) : Prop :=
  ∀ (e : OpenPartialHomeomorph (puncturedOpens (m.markImage A)) ℂ),
    e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (puncturedOpens (m.markImage A)) →
    ∀ r R : ℝ, closedBall (0 : ℂ) R \ ball 0 r ⊆ e.target →
    ∀ (c : CurveRep A) (ε : ℝ), 0 < ε →
      ∃ β : C(Circle, puncturedOpens (m.markImage A)),
        IsRegularOnCapCollar e r R β ∧
        UnorientedHomotopic β ((m.puncturedMarking A : C(_, _)).comp c.loop) ∧
        phiLengthPath q β.toBasedLoop ≤ ENNReal.ofReal
          (Real.exp t * (G (Quotient.mk _ c)).toReal + Real.exp (-t) * (H (Quotient.mk _ c)).toReal + ε)

/-- Uniform positive crossing length on the original flat ray and
diverging modulus on an intermediate ray give disjoint classes in
the original marking. Essentiality can be certified only after
placing the caps, and is required just at the times used. -/
theorem eventually_cap_disjoint_of_crossing_and_modulus
    {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    {A : Finset S} {g : ℕ} (hg : HasGenus S g) (hex : ¬ IsExceptionalType g A.card 0)
    (m₀ : MarkedStructure S) (m base : ℕ → MarkedStructure S)
    (t : ℕ → ℝ) (ht : ∀ᶠ n in atTop, 0 ≤ t n)
    (hDist : ∀ᶠ n in atTop, MarkedStructure.teichDist (A : Set S) (m n) m₀ ≤ t n)
    (G H : SimpleClass A → ℝ≥0∞) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hV : ∀ᶠ n in atTop, normSq (m n) G ≤ C * ENNReal.ofReal (Real.exp (-(2 * t n))))
    (hH : normSq m₀ H ≠ ⊤)
    (q : ∀ n, puncturedOpens ((base n).markImage A) → ℂ → ℂ)
    (hLength : ∀ᶠ n in atTop, HasRegularRayLengthBound (base n) (q n) (t n) G H)
    (γ α : ℕ → C(Circle, puncturedOpens A))
    (a : ∀ n, C(Circle, puncturedOpens ((base n).markImage A)))
    (hα : ∀ᶠ n in atTop, UnorientedHomotopic (a n) (((base n).puncturedMarking A : C(_, _)).comp (α n)))
    {r R : ℝ} {δ : ℝ≥0∞} (hδ : 0 < δ)
    (hCross : ∀ᶠ n in atTop, ∃ e : OpenPartialHomeomorph (puncturedOpens ((base n).markImage A)) ℂ,
      e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (puncturedOpens ((base n).markImage A)) ∧
      closedBall (0 : ℂ) R \ ball 0 r ⊆ e.target ∧
      ∀ β : C(Circle, puncturedOpens ((base n).markImage A)),
        IsRegularOnCapCollar e r R β → loopInt β (a n) ≠ 0 → δ ≤ phiLengthPath (q n) β.toBasedLoop)
    (hMod : Tendsto (fun n => markedMod A (m n) (γ n)) atTop (𝓝 ⊤)) :
    ∀ᶠ n in atTop, IsSimpleLoop (γ n) → IsEssentialLoop (γ n) →
      ¬ IsPeripheralLoop A (γ n) → loopInt (γ n) (α n) = 0 := by
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let M (n : ℕ) : ℝ≥0∞ := markedMod A (m n) (γ n)
  let K := Real.sqrt C.toReal + Real.sqrt (normSq m₀ H).toReal
  let u (n : ℕ) := K * Real.sqrt ((M n)⁻¹).toReal
  have hu : Tendsto u atTop (𝓝 0) := by
    have hi : Tendsto (fun n => (M n)⁻¹) atTop (𝓝 0) := by
      simpa only [ENNReal.inv_top] using (tendsto_inv_iff.2 (show Tendsto M atTop (𝓝 ⊤) from hMod))
    simpa only [u, Function.comp_def, ENNReal.toReal_zero, Real.sqrt_zero, mul_zero] using
      (((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hi).sqrt.const_mul K)
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hsmall : Tendsto (fun n => ENNReal.ofReal (u n + ε n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, add_zero, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hu.add hε))
  filter_upwards [ht, hDist, hV, hLength, hα, hCross, (tendsto_order.1 hsmall).2 _ hδ] with
    n hn hD hVn hL hAn ⟨e, he, heK, hB⟩ hsmall'
  intro hSimple hEssential hPeripheral
  by_contra hI
  let c : CurveRep A := ⟨γ n, hSimple, hEssential, hPeripheral⟩
  let β₀ : SimpleClass A := Quotient.mk _ c
  have hβM : β₀.mod (m n) = M n := SimpleClass.mod_mk (m n) c
  have hM := β₀.mod_mem_Ioo hg hex (m n)
  have hTrans := flat_length_le_of_marked_ray_norm_bounds m₀ (m n) hn hD G H hC hVn hH β₀
    hM.1.ne' hM.2.ne le_rfl
  rw [hβM] at hTrans
  have hεn : 0 < ε n := by dsimp [ε]; positivity
  obtain ⟨β, hReg, hβ, hLen⟩ := hL e he r R heK c (ε n) hεn
  have hI' : loopInt β (a n) ≠ 0 := by
    rw [loopInt_congr hβ hAn, loopInt_comp_homeomorph]
    exact hI
  exact hsmall'.not_ge ((hB β hReg hI').trans (hLen.trans (ENNReal.ofReal_le_ofReal (add_le_add_left hTrans _))))

end Thurston
