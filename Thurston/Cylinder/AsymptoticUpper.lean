module

public import Thurston.Cylinder.UpperTest
public import Thurston.Modulus.MarkedModulus

@[expose] public section

/-! # The end of the proof of `prop:cylinder-asymptotic` (Stage 5.2–5.3)

Write `f(t) = Mod_{Y_t}(α)` and `b = ∑_D Mod(D)`.
- **Lower bound** (proved, `exists_marked_tsum_le_base`): `b ≤ e^{-2t} f(t)` for all `t`.
- **Upper estimates** (what the constructed metric must supply): for every auxiliary cost `a > 0`
  there is `C_a` such that, for every `δ ∈ (0,1)`, eventually in `t`,
  `f(t) (1-δ)² ≤ e^{2t}(√b + a)² + C_a`.

**Theorem** (`tendsto_of_cylinder_estimates`). Then `e^{-2t} f(t) → b`, including `b = 0`.

**Theorem** (`upper_estimate_of_densities`). The upper estimate follows from the length–area
inequality `curveMod_mul_sq_le`. It needs a density on every testing annulus with
`(1-δ)`-long almost every circle and area at most `e^{2t}(√b + a)² + C_a`, with the time threshold
uniform over annuli.

`tendsto_markedMod_of_densities` combines the two for the marked surfaces `M t = σ^k X_t`.
`prop:cylinder-asymptotic` stays conditional on the density hypothesis `hdens`, which the
auxiliary-density construction and the short-circle compactness argument must supply.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal Real

noncomputable section

namespace Thurston

/-- The eventual upper bound `e^{-2t} f(t) ≤ b + ε`. -/
theorem eventually_le_of_cylinder_estimates (f : ℝ → ℝ≥0∞) {b : ℝ} (hb : 0 ≤ b)
    (hup : ∀ a : ℝ, 0 < a → ∃ C : ℝ, ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ T : ℝ, ∀ t ≥ T,
      f t * ENNReal.ofReal ((1 - δ) ^ 2) ≤
        ENNReal.ofReal (Real.exp (2 * t) * (Real.sqrt b + a) ^ 2 + C))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ENNReal.ofReal (Real.exp (-(2 * t))) * f t ≤ ENNReal.ofReal (b + ε) := by
  set s := Real.sqrt b with hs
  set φ : ℝ × ℝ × ℝ → ℝ := fun p => ((s + p.1) ^ 2 + p.2.2) / (1 - p.2.1) ^ 2 with hφ
  have hφc : ContinuousAt φ 0 :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)
  have hφ0 : φ 0 = b := by simp [hφ, hs, Real.sq_sqrt hb]
  have hev : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ × ℝ), φ p < b + ε :=
    hφc.eventually (gt_mem_nhds (by rw [hφ0]; linarith))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set a := r / 2 with ha
  set δ := min (r / 2) (1 / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨C, hC⟩ := hup a (by positivity)
  obtain ⟨T, hT⟩ := hC δ hδ0 hδ1
  have hlim : Tendsto (fun t => C * Real.exp (-(2 * t))) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (show (0 : ℝ) < 2 by norm_num))).const_mul C
    simpa [Function.comp_def] using h
  have hc : ∀ᶠ t in atTop, |C * Real.exp (-(2 * t))| < r / 2 := by
    have := hlim.eventually (Metric.ball_mem_nhds 0 (half_pos hr))
    filter_upwards [this] with t ht
    simpa [Metric.mem_ball, Real.dist_eq] using ht
  filter_upwards [hc, eventually_ge_atTop T] with t hct htT
  set c := C * Real.exp (-(2 * t)) with hcdef
  have hp : dist ((a, δ, c) : ℝ × ℝ × ℝ) 0 < r := by
    rw [Prod.dist_eq, Prod.dist_eq]
    simp only [Prod.fst_zero, Prod.snd_zero, Real.dist_eq, sub_zero]
    refine max_lt (by rw [abs_of_pos (by positivity)]; linarith) (max_lt ?_ (by linarith))
    rw [abs_of_pos hδ0]; exact (min_le_left _ _).trans_lt (by linarith)
  have hφp := hball hp
  have hδ' : 0 < 1 - δ := by linarith
  have hD : 0 < (1 - δ) ^ 2 := by positivity
  have h1 := hT t htT
  have hf : f t ≤ ENNReal.ofReal (Real.exp (2 * t) * (s + a) ^ 2 + C) /
      ENNReal.ofReal ((1 - δ) ^ 2) :=
    (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hD).ne')
      (Or.inl ENNReal.ofReal_ne_top)).2 h1
  have heq : Real.exp (-(2 * t)) * ((Real.exp (2 * t) * (s + a) ^ 2 + C) / (1 - δ) ^ 2) =
      φ (a, δ, c) := by
    simp only [hφ, hcdef]
    rw [mul_div_assoc', mul_add, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      one_mul, mul_comm (Real.exp (-(2 * t))) C]
  calc ENNReal.ofReal (Real.exp (-(2 * t))) * f t
      ≤ ENNReal.ofReal (Real.exp (-(2 * t))) *
          (ENNReal.ofReal (Real.exp (2 * t) * (s + a) ^ 2 + C) / ENNReal.ofReal ((1 - δ) ^ 2)) := by
        gcongr
    _ = ENNReal.ofReal (Real.exp (-(2 * t)) *
          ((Real.exp (2 * t) * (s + a) ^ 2 + C) / (1 - δ) ^ 2)) := by
        rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_div_of_pos hD]
    _ ≤ ENNReal.ofReal (b + ε) := by rw [heq]; exact ENNReal.ofReal_le_ofReal hφp.le

/-- **`prop:cylinder-asymptotic` from the lower bound and the upper estimates.** -/
theorem tendsto_of_cylinder_estimates_eventually (f : ℝ → ℝ≥0∞) {b : ℝ} (hb : 0 ≤ b)
    (hlow : ∀ᶠ t in atTop, ENNReal.ofReal b ≤ ENNReal.ofReal (Real.exp (-(2 * t))) * f t)
    (hup : ∀ a : ℝ, 0 < a → ∃ C : ℝ, ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ T : ℝ, ∀ t ≥ T,
      f t * ENNReal.ofReal ((1 - δ) ^ 2) ≤
        ENNReal.ofReal (Real.exp (2 * t) * (Real.sqrt b + a) ^ 2 + C)) :
    Tendsto (fun t => ENNReal.ofReal (Real.exp (-(2 * t))) * f t) atTop
      (𝓝 (ENNReal.ofReal b)) := by
  refine tendsto_order.2 ⟨fun a' ha' => hlow.mono fun _ ht => ha'.trans_le ht,
    fun a' ha' => ?_⟩
  obtain ⟨ε, hε, hεa⟩ : ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal (b + ε) < a' := by
    by_cases htop : a' = ⊤
    · exact ⟨1, one_pos, htop ▸ ENNReal.ofReal_lt_top⟩
    · have hlt : b < a'.toReal := by
        rw [← ENNReal.ofReal_lt_iff_lt_toReal hb htop]; exact ha'
      refine ⟨(a'.toReal - b) / 2, by linarith, ?_⟩
      rw [ENNReal.ofReal_lt_iff_lt_toReal (by linarith) htop]
      linarith
  filter_upwards [eventually_le_of_cylinder_estimates f hb hup hε] with t ht
  exact ht.trans_lt hεa

/-- The asymptotic when the lower bound holds for every parameter. -/
theorem tendsto_of_cylinder_estimates (f : ℝ → ℝ≥0∞) {b : ℝ} (hb : 0 ≤ b)
    (hlow : ∀ t, ENNReal.ofReal b ≤ ENNReal.ofReal (Real.exp (-(2 * t))) * f t)
    (hup : ∀ a : ℝ, 0 < a → ∃ C : ℝ, ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ T : ℝ, ∀ t ≥ T,
      f t * ENNReal.ofReal ((1 - δ) ^ 2) ≤
        ENNReal.ofReal (Real.exp (2 * t) * (Real.sqrt b + a) ^ 2 + C)) :
    Tendsto (fun t => ENNReal.ofReal (Real.exp (-(2 * t))) * f t) atTop
      (𝓝 (ENNReal.ofReal b)) :=
  tendsto_of_cylinder_estimates_eventually f hb (Eventually.of_forall hlow) hup

/-- **The upper estimate from test densities** (length–area, `curveMod_mul_sq_le`). -/
theorem upper_estimate_of_densities {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    {γ : C(Circle, Y)} (ρ : ConfAnnulus Y → ℂ → ℝ≥0∞) (hρm : ∀ A, Measurable (ρ A)) {δ 𝒜 : ℝ}
    (hlen : ∀ A : ConfAnnulus Y, A.HasCore γ →
      ∀ᵐ r ∂(volume.restrict (Ioo A.r₁ A.r₂)), ENNReal.ofReal (1 - δ) ≤
        ENNReal.ofReal r * ∫⁻ θ in Ioo (-π) π, ρ A (Complex.polarCoord.symm (r, θ)))
    (harea : ∀ A : ConfAnnulus Y, A.HasCore γ → ∫⁻ z in A.dom, ρ A z ^ 2 ≤ ENNReal.ofReal 𝒜)
    (hδ : δ < 1) :
    curveMod γ * ENNReal.ofReal ((1 - δ) ^ 2) ≤ ENNReal.ofReal 𝒜 := by
  rw [ENNReal.ofReal_pow (by linarith)]
  exact curveMod_mul_sq_le ρ hρm hlen harea

section Marked

open scoped Manifold ContDiff

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S}

/-- The density hypothesis of `prop:cylinder-asymptotic` on the ray `M t = σ^k X_t`: for every
auxiliary cost `a > 0` there is `C_a` such that, for every `δ ∈ (0,1)`, from some time on there is a
density on every testing annulus of class `β` with `(1-δ)`-long almost every circle and area at most
`e^{2t}(√b + a)² + C_a`. -/
def CylinderDensityHyp (M : ℝ → MarkedStructure S) (β : C(Circle, LiZhongQC.puncturedOpens A))
    (b : ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → ∃ C : ℝ, ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ T : ℝ, ∀ t ≥ T,
    ∃ ρ : ConfAnnulus (LiZhongQC.puncturedOpens ((M t).markImage A)) → ℂ → ℝ≥0∞,
      (∀ Ann, Measurable (ρ Ann)) ∧
      (∀ Ann : ConfAnnulus (LiZhongQC.puncturedOpens ((M t).markImage A)),
        Ann.HasCore (((M t).puncturedMarking A : C(LiZhongQC.puncturedOpens A,
          LiZhongQC.puncturedOpens ((M t).markImage A))).comp β) →
        ∀ᵐ r ∂(volume.restrict (Ioo Ann.r₁ Ann.r₂)), ENNReal.ofReal (1 - δ) ≤
          ENNReal.ofReal r * ∫⁻ θ in Ioo (-π) π, ρ Ann (Complex.polarCoord.symm (r, θ))) ∧
      (∀ Ann : ConfAnnulus (LiZhongQC.puncturedOpens ((M t).markImage A)),
        Ann.HasCore (((M t).puncturedMarking A : C(LiZhongQC.puncturedOpens A,
          LiZhongQC.puncturedOpens ((M t).markImage A))).comp β) →
        ∫⁻ z in Ann.dom, ρ Ann z ^ 2 ≤
          ENNReal.ofReal (Real.exp (2 * t) * (Real.sqrt b + a) ^ 2 + C))

/-- **`prop:cylinder-asymptotic`, conditional on the density hypothesis.** With the lower bound
`b ≤ e^{-2t} Mod_{M t}(β)` (`exists_marked_tsum_le_base`) and `CylinderDensityHyp`,
`e^{-2t} Mod_{M t}(β) → b`. -/
theorem tendsto_markedMod_of_densities_eventually (M : ℝ → MarkedStructure S)
    (β : C(Circle, LiZhongQC.puncturedOpens A)) {b : ℝ} (hb : 0 ≤ b)
    (hlow : ∀ᶠ t in atTop, ENNReal.ofReal b ≤ ENNReal.ofReal (Real.exp (-(2 * t))) * markedMod A (M t) β)
    (hdens : CylinderDensityHyp M β b) :
    Tendsto (fun t => ENNReal.ofReal (Real.exp (-(2 * t))) * markedMod A (M t) β) atTop
      (𝓝 (ENNReal.ofReal b)) := by
  refine tendsto_of_cylinder_estimates_eventually _ hb hlow fun a ha => ?_
  obtain ⟨C, hC⟩ := hdens a ha
  refine ⟨C, fun δ hδ0 hδ1 => ?_⟩
  obtain ⟨T, hT⟩ := hC δ hδ0 hδ1
  refine ⟨T, fun t ht => ?_⟩
  obtain ⟨ρ, hρm, hlen, harea⟩ := hT t ht
  exact upper_estimate_of_densities ρ hρm hlen harea hδ1

/-- The marked asymptotic when the lower bound holds for every parameter. -/
theorem tendsto_markedMod_of_densities (M : ℝ → MarkedStructure S)
    (β : C(Circle, LiZhongQC.puncturedOpens A)) {b : ℝ} (hb : 0 ≤ b)
    (hlow : ∀ t, ENNReal.ofReal b ≤ ENNReal.ofReal (Real.exp (-(2 * t))) * markedMod A (M t) β)
    (hdens : CylinderDensityHyp M β b) :
    Tendsto (fun t => ENNReal.ofReal (Real.exp (-(2 * t))) * markedMod A (M t) β) atTop
      (𝓝 (ENNReal.ofReal b)) :=
  tendsto_markedMod_of_densities_eventually M β hb (Eventually.of_forall hlow) hdens

end Marked

end Thurston
