module

public import Thurston.Cylinder.CylinderWinding
public import Thurston.Cylinder.CloseLoops

@[expose] public section

/-! # Case (g) of the limit step at finite `n` (Q0008 proposal)

If the limit loop `β` is essential and lies in a counted flat cylinder `D_j`, then every loop near
`β` (compact-open topology), parametrised as `F ∘ c` with the a.e.-circle regularity, has
`ρ_A`-length at least one for the cylinder density. Applied to the approximating circles, whose
transferred lengths are at most `1 - δ`, this gives the contradiction of case (g).

* `eventually_one_le_lintegral_annulusCoeff`, `annulusCoeff_mono`, `circleFrom`, `lintegral_circleFrom`,
  `eventually_one_le_circle_integral` (the form of the circle bounds `circle_wLength_le_marked`),
  `one_le_circle_integral_of_mem` (original circles, ANSWER Q0008).
* `isEssentialLoop_reverseLoop`, `ConfAnnulus.isEssentialLoop_radialLoop`, `ConfAnnulus.radialLoop_circleExp`:
  testing circles of an annulus with essential core class are essential loops.
* `IsPeriphVia`, `IsPeriphVia.of_homotopic`, `IsPeriphVia.reverse`, `IsPeriphVia.of_homeomorph`,
  `ConfAnnulus.not_periph_radialLoop`:
  testing circles of a nonperipheral class are nonperipheral (chord bound, ANSWER Q0015).
-/

open Set Filter Topology MeasureTheory LiZhongQC
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- **Case (g) at finite `n`**: loops near an essential loop inside a counted cylinder have
cylinder-density `ρ_A`-length at least one. -/
theorem eventually_one_le_lintegral_annulusCoeff {q : Y → ℂ → ℂ} {ι : Type*}
    (D : ι → FlatCylChart q) (j : ι)
    (hlaw : ∀ (x y : Y) (z : ℂ), z ∈ (chartAt ℂ x).target →
      (chartAt ℂ x).symm z ∈ (chartAt ℂ y).source →
      (chartAt ℂ x).symm z ∈ (D j).F '' flatStrip (D j).w →
      q x z = q y (chartTransition y x z) * deriv (chartTransition y x) z ^ 2)
    {β : C(Circle, Y)} (hβ : ∀ t, β t ∈ (D j).F '' flatStrip (D j).w) (hess : IsEssentialLoop β) :
    ∀ᶠ γ in 𝓝 β, ∀ (F : ℂ → Y) (c : ℝ → ℂ), Continuous c → (∀ θ, DifferentiableAt ℝ c θ) →
      (∀ θ, γ (Circle.exp θ) = F (c θ)) → (∀ θ, ContinuousAt F (c θ)) →
      (∀ θ₀ : ℝ, ∃ (x : Y) (c₀ d₀ : ℝ), c₀ < θ₀ ∧ θ₀ < d₀ ∧
        (∀ θ ∈ Icc c₀ d₀, F (c θ) ∈ (chartAt ℂ x).source) ∧
        AbsolutelyContinuousOnInterval (fun θ => chartAt ℂ x (F (c θ))) c₀ d₀) →
      (∀ᵐ θ : ℝ, DifferentiableAt ℝ (fun z' => chartAt ℂ (F (c θ)) (F z')) (c θ)) →
      1 ≤ ∫⁻ r in Ioc 0 (2 * Real.pi), annulusCoeff (cylDensity D) F (c r) * ‖deriv c r‖ₑ := by
  have himg : (D j).F '' flatStrip (D j).w =
      (D j).annulus.e '' LiZhongQC.annulus (D j).annulus.r₁ (D j).annulus.r₂ := by
    rw [← (D j).image_annulus]; rfl
  have hβ' : ∀ t, β t ∈ (D j).annulus.e '' LiZhongQC.annulus (D j).annulus.r₁ (D j).annulus.r₂ :=
    fun t => himg ▸ hβ t
  filter_upwards [(D j).annulus.eventually_essential hβ' hess] with γ ⟨hγA, hγess⟩
  intro F c hc hcd hγ hFc hloc hd
  refine one_le_lintegral_annulusCoeff_of_essential_mem D j hlaw γ hγess hc hcd hγ
    (fun θ => ?_) hFc hloc hd
  rw [himg, ← hγ θ]; exact hγA _


omit [IsManifold 𝓘(ℂ) ω Y] in
/-- The annulus coefficient is monotone in the density. -/
theorem annulusCoeff_mono {ρ ρ' : Y → ℂ → ℝ≥0∞} (h : ∀ y z, ρ y z ≤ ρ' y z) (F : ℂ → Y) (z : ℂ) :
    annulusCoeff ρ F z ≤ annulusCoeff ρ' F z := by
  unfold annulusCoeff; gcongr; exact h _ _

/-- The circle `r ↦ exp(s + (r - π) i)`, starting at angle `-π`. -/
def circleFrom (s : ℝ) (r : ℝ) : ℂ := Complex.exp ((s : ℂ) + ((r - Real.pi : ℝ) : ℂ) * Complex.I)

theorem hasDerivAt_circleFrom (s r : ℝ) :
    HasDerivAt (circleFrom s) (circleFrom s r * Complex.I) r := by
  have h1 : HasDerivAt (fun r : ℝ => ((s : ℂ) + ((r - Real.pi : ℝ) : ℂ) * Complex.I))
      Complex.I r := by
    have := ((hasDerivAt_id r).sub_const Real.pi).ofReal_comp
    simpa using (this.mul_const Complex.I).const_add (s : ℂ)
  exact (Complex.hasDerivAt_exp _).comp r h1

theorem continuous_circleFrom (s : ℝ) : Continuous (circleFrom s) := by
  unfold circleFrom; fun_prop

theorem norm_deriv_circleFrom (s r : ℝ) : ‖deriv (circleFrom s) r‖ₑ = ENNReal.ofReal (Real.exp s) := by
  rw [(hasDerivAt_circleFrom s r).deriv, ← ofReal_norm, norm_mul, Complex.norm_I, mul_one,
    circleFrom, Complex.norm_exp]
  simp

/-- **Circle integrals in the form of the circle bounds**: `∫_{(0,2π]} g(c) |c'| = e^s ∫_{(-π,π)} g`. -/
theorem lintegral_circleFrom (g : ℂ → ℝ≥0∞) (s : ℝ) :
    ∫⁻ r in Ioc 0 (2 * Real.pi), g (circleFrom s r) * ‖deriv (circleFrom s) r‖ₑ =
      ENNReal.ofReal (Real.exp s) *
        ∫⁻ θ in Ioo (-Real.pi) Real.pi, g (Complex.exp ((s : ℂ) + (θ : ℂ) * Complex.I)) := by
  simp_rw [norm_deriv_circleFrom]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_comm]
  congr 1
  rw [setLIntegral_congr Ioo_ae_eq_Ioc]
  have hpre : (fun r : ℝ => r - Real.pi) ⁻¹' Ioc (-Real.pi) Real.pi = Ioc 0 (2 * Real.pi) := by
    ext r; simp only [mem_preimage, mem_Ioc]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;>
      linarith
  rw [← hpre]
  exact (measurePreserving_sub_right volume Real.pi).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.subRight Real.pi).measurableEmbedding
    (fun θ => g (Complex.exp ((s : ℂ) + (θ : ℂ) * Complex.I))) _

/-- **Case (g) in the form of the circle bounds**: for a density `ρ ≥ cylDensity`, a circle of the
marked annulus whose loop is near the essential loop `β` inside a counted cylinder has
`1 ≤ e^s ∫_{(-π,π)} ρ_A(e^{s+iθ}) dθ`. -/
theorem eventually_one_le_circle_integral {q : Y → ℂ → ℂ} {ι : Type*}
    (D : ι → FlatCylChart q) (j : ι)
    (hlaw : ∀ (x y : Y) (z : ℂ), z ∈ (chartAt ℂ x).target →
      (chartAt ℂ x).symm z ∈ (chartAt ℂ y).source →
      (chartAt ℂ x).symm z ∈ (D j).F '' flatStrip (D j).w →
      q x z = q y (chartTransition y x z) * deriv (chartTransition y x) z ^ 2)
    {β : C(Circle, Y)} (hβ : ∀ t, β t ∈ (D j).F '' flatStrip (D j).w) (hess : IsEssentialLoop β)
    {ρ : Y → ℂ → ℝ≥0∞} (hρ : ∀ y z, cylDensity D y z ≤ ρ y z) :
    ∀ᶠ γ in 𝓝 β, ∀ (F : ℂ → Y) (s : ℝ), (∀ θ, γ (Circle.exp θ) = F (circleFrom s θ)) →
      (∀ θ, ContinuousAt F (circleFrom s θ)) →
      (∀ θ₀ : ℝ, ∃ (x : Y) (c₀ d₀ : ℝ), c₀ < θ₀ ∧ θ₀ < d₀ ∧
        (∀ θ ∈ Icc c₀ d₀, F (circleFrom s θ) ∈ (chartAt ℂ x).source) ∧
        AbsolutelyContinuousOnInterval (fun θ => chartAt ℂ x (F (circleFrom s θ))) c₀ d₀) →
      (∀ᵐ θ : ℝ, DifferentiableAt ℝ (fun z' => chartAt ℂ (F (circleFrom s θ)) (F z'))
        (circleFrom s θ)) →
      1 ≤ ENNReal.ofReal (Real.exp s) *
        ∫⁻ θ in Ioo (-Real.pi) Real.pi, annulusCoeff ρ F (Complex.exp ((s : ℂ) + (θ : ℂ) * Complex.I)) := by
  filter_upwards [eventually_one_le_lintegral_annulusCoeff D j hlaw hβ hess] with γ hγ
  intro F s hγF hFc hloc hd
  have h1 := hγ F (circleFrom s) (continuous_circleFrom s)
    (fun θ => (hasDerivAt_circleFrom s θ).differentiableAt) hγF hFc hloc hd
  rw [lintegral_circleFrom (fun z => annulusCoeff (cylDensity D) F z) s] at h1
  refine h1.trans ?_
  gcongr with θ
  exact annulusCoeff_mono hρ F _

/-- **Case (g) for an original circle** (ANSWER Q0008): an essential circle loop of the marked
annulus (core class) contained in a counted cylinder has `1 ≤ e^s ∫_{(-π,π)} ρ_A(e^{s+iθ}) dθ` for any
`ρ ≥ cylDensity`. -/
theorem one_le_circle_integral_of_mem {q : Y → ℂ → ℂ} {ι : Type*}
    (D : ι → FlatCylChart q) (j : ι)
    (hlaw : ∀ (x y : Y) (z : ℂ), z ∈ (chartAt ℂ x).target →
      (chartAt ℂ x).symm z ∈ (chartAt ℂ y).source →
      (chartAt ℂ x).symm z ∈ (D j).F '' flatStrip (D j).w →
      q x z = q y (chartTransition y x z) * deriv (chartTransition y x) z ^ 2)
    {ρ : Y → ℂ → ℝ≥0∞} (hρ : ∀ y z, cylDensity D y z ≤ ρ y z)
    (γ : C(Circle, Y)) (hess : IsEssentialLoop γ) (F : ℂ → Y) (s : ℝ)
    (hγF : ∀ θ, γ (Circle.exp θ) = F (circleFrom s θ))
    (hmem : ∀ θ, F (circleFrom s θ) ∈ (D j).F '' flatStrip (D j).w)
    (hFc : ∀ θ, ContinuousAt F (circleFrom s θ))
    (hloc : ∀ θ₀ : ℝ, ∃ (x : Y) (c₀ d₀ : ℝ), c₀ < θ₀ ∧ θ₀ < d₀ ∧
      (∀ θ ∈ Icc c₀ d₀, F (circleFrom s θ) ∈ (chartAt ℂ x).source) ∧
      AbsolutelyContinuousOnInterval (fun θ => chartAt ℂ x (F (circleFrom s θ))) c₀ d₀)
    (hd : ∀ᵐ θ : ℝ, DifferentiableAt ℝ (fun z' => chartAt ℂ (F (circleFrom s θ)) (F z'))
      (circleFrom s θ)) :
    1 ≤ ENNReal.ofReal (Real.exp s) *
      ∫⁻ θ in Ioo (-Real.pi) Real.pi, annulusCoeff ρ F (Complex.exp ((s : ℂ) + (θ : ℂ) * Complex.I)) := by
  have h1 := one_le_lintegral_annulusCoeff_of_essential_mem D j hlaw γ hess (continuous_circleFrom s)
    (fun θ => (hasDerivAt_circleFrom s θ).differentiableAt) hγF hmem hFc hloc hd
  rw [lintegral_circleFrom (fun z => annulusCoeff (cylDensity D) F z) s] at h1
  refine h1.trans ?_
  gcongr with θ
  exact annulusCoeff_mono hρ F _

/-- The original-circle bound with essentiality measured in the punctured surface containing
the counted cylinder. -/
theorem one_le_circle_integral_of_mem_subspace {q : Y → ℂ → ℂ} {ι : Type*}
    (D : ι → FlatCylChart q) (j : ι)
    (hlaw : ∀ (x y : Y) (z : ℂ), z ∈ (chartAt ℂ x).target →
      (chartAt ℂ x).symm z ∈ (chartAt ℂ y).source →
      (chartAt ℂ x).symm z ∈ (D j).F '' flatStrip (D j).w →
      q x z = q y (chartTransition y x z) * deriv (chartTransition y x) z ^ 2)
    {ρ : Y → ℂ → ℝ≥0∞} (hρ : ∀ y z, cylDensity D y z ≤ ρ y z)
    {U : Set Y} (hDU : (D j).F '' flatStrip (D j).w ⊆ U)
    (γ : C(Circle, U)) (hess : IsEssentialLoop γ) (F : ℂ → Y) (s : ℝ)
    (hγF : ∀ θ, (γ (Circle.exp θ) : Y) = F (Complex.exp ((s : ℂ) + (θ : ℂ) * Complex.I)))
    (hmem : ∀ θ : ℝ, F (Complex.exp ((s : ℂ) + (θ : ℂ) * Complex.I)) ∈ (D j).F '' flatStrip (D j).w)
    (hFc : ∀ θ : ℝ, ContinuousAt F (Complex.exp ((s : ℂ) + (θ : ℂ) * Complex.I)))
    (hloc : ∀ θ₀ : ℝ, ∃ (x : Y) (c₀ d₀ : ℝ), c₀ < θ₀ ∧ θ₀ < d₀ ∧
      (∀ θ ∈ Icc c₀ d₀, F (Complex.exp ((s : ℂ) + (θ : ℂ) * Complex.I)) ∈ (chartAt ℂ x).source) ∧
      AbsolutelyContinuousOnInterval (fun θ => chartAt ℂ x (F (Complex.exp ((s : ℂ) + (θ : ℂ) * Complex.I)))) c₀ d₀)
    (hd : ∀ᵐ θ : ℝ, DifferentiableAt ℝ (fun z' => chartAt ℂ (F (Complex.exp ((s : ℂ) + (θ : ℂ) * Complex.I))) (F z'))
      (Complex.exp ((s : ℂ) + (θ : ℂ) * Complex.I))) :
    1 ≤ ENNReal.ofReal (Real.exp s) *
      ∫⁻ θ in Ioo (-Real.pi) Real.pi, annulusCoeff ρ F (Complex.exp ((s : ℂ) + (θ : ℂ) * Complex.I)) := by
  let c : ℝ → ℂ := fun θ => Complex.exp ((s : ℂ) + (θ : ℂ) * Complex.I)
  have hc (θ : ℝ) : HasDerivAt c (c θ * Complex.I) θ := by
    have h : HasDerivAt (fun θ' : ℝ => (s : ℂ) + (θ' : ℂ) * Complex.I) Complex.I θ := by
      simpa using (((hasDerivAt_id θ).ofReal_comp).mul_const Complex.I).const_add (s : ℂ)
    simpa [c] using h.cexp
  have hcont : Continuous c := continuous_iff_continuousAt.2 fun θ => (hc θ).continuousAt
  have hspd (θ : ℝ) : ‖deriv c θ‖ₑ = ENNReal.ofReal (Real.exp s) := by
    rw [(hc θ).deriv, ← ofReal_norm, norm_mul, Complex.norm_I, mul_one]
    dsimp [c]
    rw [Complex.norm_exp]
    simp
  have h1 := one_le_lintegral_annulusCoeff_of_essential_mem_subspace D j hlaw hDU γ hess hcont
    (fun θ => (hc θ).differentiableAt) hγF hmem hFc hloc hd (-Real.pi)
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring] at h1
  refine h1.trans ?_
  change (∫⁻ θ in Ioc (-Real.pi) Real.pi, annulusCoeff (cylDensity D) F (c θ) *
      ‖deriv c θ‖ₑ) ≤ ENNReal.ofReal (Real.exp s) *
        ∫⁻ θ in Ioo (-Real.pi) Real.pi, annulusCoeff ρ F (c θ)
  rw [← setLIntegral_congr Ioo_ae_eq_Ioc, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun θ => by
    rw [hspd, mul_comm]
    exact mul_le_mul_right (annulusCoeff_mono hρ F _) _

/-- If the limit is inside a counted cylinder, the original testing circles eventually
lie in that cylinder too. Essentiality and the length integral can be used on the original
circles, whose ranges agree with those of the reparametrised loops. -/
theorem false_of_short_circles_limiting_in_cylinder {q : Y → ℂ → ℂ} {ι : Type*}
    (D : ι → FlatCylChart q) (j : ι)
    (hlaw : ∀ (x y : Y) (z : ℂ), z ∈ (chartAt ℂ x).target →
      (chartAt ℂ x).symm z ∈ (chartAt ℂ y).source →
      (chartAt ℂ x).symm z ∈ (D j).F '' flatStrip (D j).w →
      q x z = q y (chartTransition y x z) * deriv (chartTransition y x) z ^ 2)
    {ρ : Y → ℂ → ℝ≥0∞} (hρ : ∀ y z, cylDensity D y z ≤ ρ y z)
    {U : Set Y} (hDU : (D j).F '' flatStrip (D j).w ⊆ U)
    {g : ℕ → C(Icc (0 : ℝ) 1, Y)} {γ : C(Icc (0 : ℝ) 1, Y)}
    (hlim : Tendsto g atTop (𝓝 γ)) (hγ : ∀ x, γ x ∈ (D j).F '' flatStrip (D j).w)
    (Γ : ℕ → C(Circle, U)) (hess : ∀ k, IsEssentialLoop (Γ k))
    (hrange : ∀ k, range (g k) = range fun t => (Γ k t : Y))
    (F : ℕ → ℂ → Y) (s : ℕ → ℝ) :
    let c : ℕ → ℝ → ℂ := fun k θ => Complex.exp ((s k : ℂ) + (θ : ℂ) * Complex.I)
    (∀ k θ, (Γ k (Circle.exp θ) : Y) = F k (c k θ)) →
    (∀ k θ, ContinuousAt (F k) (c k θ)) →
    (∀ k (θ₀ : ℝ), ∃ (x : Y) (a b : ℝ), a < θ₀ ∧ θ₀ < b ∧
      (∀ θ ∈ Icc a b, F k (c k θ) ∈ (chartAt ℂ x).source) ∧
      AbsolutelyContinuousOnInterval (fun θ => chartAt ℂ x (F k (c k θ))) a b) →
    (∀ k, ∀ᵐ θ : ℝ, DifferentiableAt ℝ
      (fun z' => chartAt ℂ (F k (c k θ)) (F k z')) (c k θ)) →
    (∀ k, ENNReal.ofReal (Real.exp (s k)) *
      ∫⁻ θ in Ioo (-Real.pi) Real.pi, annulusCoeff ρ (F k) (c k θ) < 1) → False := by
  intro c hΓ hFc hloc hd hshort
  have hmaps : MapsTo γ univ ((D j).F '' flatStrip (D j).w) := fun x _ => hγ x
  obtain ⟨k, hk⟩ :=
    (hlim.eventually (ContinuousMap.eventually_mapsTo isCompact_univ (D j).isOpen_image hmaps)).exists
  have hmem (θ : ℝ) : F k (c k θ) ∈ (D j).F '' flatStrip (D j).w := by
    rw [← hΓ k θ]
    obtain ⟨x, hx⟩ : (Γ k (Circle.exp θ) : Y) ∈ range (g k) := by
      rw [hrange k]
      exact mem_range_self _
    rw [← hx]
    exact hk (mem_univ x)
  exact (not_le_of_gt (hshort k))
    (one_le_circle_integral_of_mem_subspace D j hlaw hρ hDU (Γ k) (hess k) (F k) (s k)
      (hΓ k) hmem (hFc k) (hloc k) (hd k))

omit [IsManifold 𝓘(ℂ) ω Y] in
/-- Reversal preserves essentiality. -/
theorem isEssentialLoop_reverseLoop {γ : C(Circle, Y)} (h : IsEssentialLoop γ) :
    IsEssentialLoop (reverseLoop γ) := by
  intro y hy
  apply h y
  have := homotopic_reverseLoop hy
  rw [reverseLoop_reverseLoop] at this
  have hc : reverseLoop (ContinuousMap.const Circle y) = ContinuousMap.const Circle y := by
    ext t; simp [reverseLoop]
  rwa [hc] at this

omit [IsManifold 𝓘(ℂ) ω Y] in
/-- **The testing circles of an annulus of an essential class are essential** (ANSWER Q0008). -/
theorem ConfAnnulus.isEssentialLoop_radialLoop (A : ConfAnnulus Y) {γ : C(Circle, Y)}
    (hc : A.HasCore γ) (hess : IsEssentialLoop γ) {ρ : ℝ} (hρ : A.r₁ < ρ ∧ ρ < A.r₂) :
    IsEssentialLoop (A.radialLoop ρ hρ) := by
  intro y hy
  have hcore : A.core.Homotopic (ContinuousMap.const Circle y) :=
    (A.radialLoop_homotopic A.coreRadius_mem hρ).trans hy
  rcases hc with h | h
  · exact hess y (h.symm.trans hcore)
  · exact isEssentialLoop_reverseLoop hess y (h.symm.trans hcore)

omit [IsManifold 𝓘(ℂ) ω Y] in
/-- The radial loop at radius `e^s` in angle coordinates. -/
theorem ConfAnnulus.radialLoop_circleExp (A : ConfAnnulus Y) (s θ : ℝ)
    (h : A.r₁ < Real.exp s ∧ Real.exp s < A.r₂) :
    A.radialLoop (Real.exp s) h (Circle.exp θ) =
      A.e (Complex.exp ((s : ℂ) + (θ : ℂ) * Complex.I)) := by
  show A.e ((Real.exp s : ℂ) * (Circle.exp θ : ℂ)) = _
  rw [Circle.coe_exp, Complex.ofReal_exp, ← Complex.exp_add]

/-- The peripherality condition at a set of marks `M` (as in `IsPeripheralLoop` and
`exists_dist_loops_trivial_or_peripheral`), for loops in a space `Y` mapped to `Z` by `ι`. -/
def IsPeriphVia {Z : Type*} [TopologicalSpace Z] (ι : Y → Z) (M : Set Z) (γ : C(Circle, Y)) :
    Prop :=
  ∃ a ∈ M, ∀ U ∈ 𝓝 a, ∃ γ' : C(Circle, Y), γ'.Homotopic γ ∧ ∀ t, ι (γ' t) ∈ U

omit [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] in
theorem IsPeriphVia.of_homotopic {Z : Type*} [TopologicalSpace Z] {ι : Y → Z} {M : Set Z}
    {γ₁ γ₂ : C(Circle, Y)} (h : γ₁.Homotopic γ₂) (hp : IsPeriphVia ι M γ₁) :
    IsPeriphVia ι M γ₂ := by
  obtain ⟨a, ha, hU⟩ := hp
  refine ⟨a, ha, fun U hU' => ?_⟩
  obtain ⟨γ', h', ht⟩ := hU U hU'
  exact ⟨γ', h'.trans h, ht⟩

omit [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] in
theorem IsPeriphVia.reverse {Z : Type*} [TopologicalSpace Z] {ι : Y → Z} {M : Set Z}
    {γ : C(Circle, Y)} (hp : IsPeriphVia ι M γ) : IsPeriphVia ι M (reverseLoop γ) := by
  obtain ⟨a, ha, hU⟩ := hp
  refine ⟨a, ha, fun U hU' => ?_⟩
  obtain ⟨γ', h', ht⟩ := hU U hU'
  exact ⟨reverseLoop γ', homotopic_reverseLoop h', fun t => ht _⟩

omit [IsManifold 𝓘(ℂ) ω Y] in
/-- **The testing circles of an annulus of a nonperipheral class are nonperipheral.** -/
theorem ConfAnnulus.not_periph_radialLoop {Z : Type*} [TopologicalSpace Z] {ι : Y → Z}
    {M : Set Z} (A : ConfAnnulus Y) {γ : C(Circle, Y)} (hc : A.HasCore γ)
    (hper : ¬ IsPeriphVia ι M γ) {ρ : ℝ} (hρ : A.r₁ < ρ ∧ ρ < A.r₂) :
    ¬ IsPeriphVia ι M (A.radialLoop ρ hρ) := by
  intro hp
  have hcore : IsPeriphVia ι M A.core :=
    hp.of_homotopic (A.radialLoop_homotopic hρ A.coreRadius_mem)
  rcases hc with h | h
  · exact hper (hcore.of_homotopic h)
  · have := (hcore.of_homotopic h).reverse
    rw [reverseLoop_reverseLoop] at this
    exact hper this

omit [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] in
/-- **Peripherality under homeomorphisms** compatible with ambient homeomorphisms that respect the
marks: if `ι₂ ∘ Φ = H ∘ ι₁` and `H` maps `M₁` onto `M₂`, peripherality of `Φ ∘ γ` gives that of `γ`. -/
theorem IsPeriphVia.of_homeomorph {Y₂ Z₁ Z₂ : Type*} [TopologicalSpace Y₂] [TopologicalSpace Z₁]
    [TopologicalSpace Z₂] {ι₁ : Y → Z₁} {ι₂ : Y₂ → Z₂} {M₁ : Set Z₁} {M₂ : Set Z₂}
    (Φ : Y ≃ₜ Y₂) (H : Z₁ ≃ₜ Z₂) (hcomm : ∀ y, ι₂ (Φ y) = H (ι₁ y))
    (hM : ∀ a ∈ M₂, H.symm a ∈ M₁) {γ : C(Circle, Y)}
    (hp : IsPeriphVia ι₂ M₂ ((Φ : C(Y, Y₂)).comp γ)) : IsPeriphVia ι₁ M₁ γ := by
  obtain ⟨a, ha, hU⟩ := hp
  refine ⟨H.symm a, hM a ha, fun U hU' => ?_⟩
  have hU2 : H.symm ⁻¹' U ∈ 𝓝 a := H.symm.continuous.continuousAt.preimage_mem_nhds hU'
  obtain ⟨γ', h', ht⟩ := hU _ hU2
  refine ⟨(Φ.symm : C(Y₂, Y)).comp γ', ?_, fun t => ?_⟩
  · have := (ContinuousMap.Homotopic.refl (Φ.symm : C(Y₂, Y))).comp h'
    have e : (Φ.symm : C(Y₂, Y)).comp ((Φ : C(Y, Y₂)).comp γ) = γ := by
      ext t
      simp
    rwa [e] at this
  · have h1 : ι₂ (Φ (Φ.symm (γ' t))) = H (ι₁ (Φ.symm (γ' t))) := hcomm _
    rw [Homeomorph.apply_symm_apply] at h1
    have h2 : ι₁ (Φ.symm (γ' t)) = H.symm (ι₂ (γ' t)) := by
      rw [h1, Homeomorph.symm_apply_apply]
    show ι₁ (Φ.symm (γ' t)) ∈ U
    rw [h2]
    exact ht t
end Thurston
