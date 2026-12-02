module

public import LiZhongQC.Basic
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Connected.LocallyConnected

@[expose] public section

/-! # Homeomorphisms of round annuli carry the core circle to ± the core circle

**Theorem** (`exists_homotopy_core_of_leftInverse`). Let `Φ` map `{r₁ < |z| < r₂}` continuously
into `{s₁ < |z| < s₂}`, and suppose it has a continuous left inverse `Ψ` there (for example `Φ` a
homeomorphism between the annuli). Then there is `d ∈ {1, -1}` such that for any radii
`r₁ < ρ < r₂` and `s₁ < ρ' < s₂`, the loop `t ↦ Φ(ρ t)` is homotopic inside `{s₁ < |z| < s₂}` to
`t ↦ ρ' t^d`.

This is the topological input for transporting core classes of embedded annuli
(`Thurston/Modulus/CurveModulus.lean`). It is used when a quasiconformal image of an annulus is
straightened and then put into canonical round form.

**Proof.** Everything is lifted along `exp` from the strip `{log r₁ < Re z < log r₂}`, which is
convex and so simply connected.
- `Φ ∘ exp` lifts to `F` between the strips, with `F(z + 2πi) = F(z) + 2πi d` for a constant
  `d ∈ ℤ` (`exists_strip_shift`), and likewise `Ψ` lifts to `G` with shift `d'`.
- `G ∘ F` lifts the identity, so it is a translation, and comparing shifts gives `d d' = 1`.
- The straight-line homotopy between the lift `θ ↦ F(log ρ + iθ)` and `θ ↦ log ρ' + i d θ` stays in
  the convex strip. Its difference is `2π`-periodic and so descends to the circle.
-/

open Set Complex Topology LiZhongQC
open scoped Real

noncomputable section

namespace Thurston

/-- The vertical strip `{a < Re z < b}`. -/
def strip (a b : ℝ) : Set ℂ := {z | a < z.re ∧ z.re < b}

theorem isOpen_strip (a b : ℝ) : IsOpen (strip a b) :=
  (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)

theorem convex_strip (a b : ℝ) : Convex ℝ (strip a b) := by
  show Convex ℝ (Complex.reLm ⁻¹' Ioo a b)
  exact (convex_Ioo a b).linear_preimage Complex.reLm

theorem add_int_mul_mem_strip {a b : ℝ} {z : ℂ} (hz : z ∈ strip a b) (n : ℤ) :
    z + n * (2 * π * I) ∈ strip a b := by
  simpa [strip] using hz

theorem exp_mem_annulus_iff {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₂ : 0 < r₂) (z : ℂ) :
    exp z ∈ annulus r₁ r₂ ↔ z ∈ strip (Real.log r₁) (Real.log r₂) := by
  simp only [annulus, strip, mem_ofPred_eq, Complex.norm_exp]
  rw [Real.log_lt_iff_lt_exp h₁, Real.lt_log_iff_exp_lt h₂]

theorem log_mem_strip {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₂ : 0 < r₂) {w : ℂ} (hw : w ∈ annulus r₁ r₂) :
    log w ∈ strip (Real.log r₁) (Real.log r₂) := by
  have hw0 : w ≠ 0 := by
    rintro rfl; have := hw.1; simp at this; linarith
  rw [← exp_mem_annulus_iff h₁ h₂, exp_log hw0]; exact hw

/-- A continuous function on a preconnected set with values in `2πiℤ` is constant. -/
theorem eq_of_mem_zmultiples {S : Set ℂ} (hS : IsPreconnected S) {g : ℂ → ℂ}
    (hg : ContinuousOn g S) (h : ∀ z ∈ S, ∃ n : ℤ, g z = n * (2 * π * I)) {x y : ℂ}
    (hx : x ∈ S) (hy : y ∈ S) : g x = g y := by
  have hT : IsDiscrete ((AddSubgroup.zmultiples (2 * π * I) : AddSubgroup ℂ) : Set ℂ) :=
    SetLike.isDiscrete_iff_discreteTopology.2 (NormedSpace.discreteTopology_zmultiples _)
  refine hS.constant_of_mapsTo hT hg (fun z hz => ?_) hx hy
  obtain ⟨n, hn⟩ := h z hz
  exact AddSubgroup.mem_zmultiples_iff.2 ⟨n, by rw [hn, zsmul_eq_mul]⟩

/-- **Lifting along `exp`.** A continuous map between round annuli lifts to the strips. -/
theorem exists_strip_lift {r₁ r₂ s₁ s₂ : ℝ} (hr : 0 < r₁) (hr' : r₁ < r₂) (hs : 0 < s₁)
    (hs' : s₁ < s₂) {Φ : ℂ → ℂ} (hΦ : ContinuousOn Φ (annulus r₁ r₂))
    (hm : MapsTo Φ (annulus r₁ r₂) (annulus s₁ s₂)) :
    ∃ F : ℂ → ℂ, ContinuousOn F (strip (Real.log r₁) (Real.log r₂)) ∧
      MapsTo F (strip (Real.log r₁) (Real.log r₂)) (strip (Real.log s₁) (Real.log s₂)) ∧
      ∀ z ∈ strip (Real.log r₁) (Real.log r₂), exp (F z) = Φ (exp z) := by
  have hr₂ : 0 < r₂ := hr.trans hr'
  have hs₂ : 0 < s₂ := hs.trans hs'
  set Sr := strip (Real.log r₁) (Real.log r₂)
  set Ss := strip (Real.log s₁) (Real.log s₂)
  -- the covering `exp : Ss → annulus s₁ s₂`
  have hsub : annulus s₁ s₂ ⊆ ({0}ᶜ : Set ℂ) := by
    intro w hw h0
    rw [mem_singleton_iff] at h0
    have := hw.1; rw [h0, norm_zero] at this; linarith
  have hcov := (Complex.isCoveringMapOn_exp.mono hsub).isCoveringMap_restrictPreimage
  have heq : exp ⁻¹' annulus s₁ s₂ = Ss := by
    ext z; exact exp_mem_annulus_iff hs hs₂ z
  have hp : IsCoveringMap (fun z : Ss => (⟨exp z, (exp_mem_annulus_iff hs hs₂ z).2 z.2⟩ :
      annulus s₁ s₂)) := by
    convert hcov.comp_homeomorph (.setCongr heq.symm) using 1
    funext z; rfl
  -- the strip `Sr` is simply connected and locally path connected
  have hne : Sr.Nonempty := ⟨((Real.log r₁ + Real.log r₂) / 2 : ℝ), by
    have := Real.log_lt_log hr hr'
    simp only [Sr, strip, mem_ofPred_eq, ofReal_re]; constructor <;> linarith⟩
  haveI : ContractibleSpace Sr := (convex_strip _ _).contractibleSpace hne
  haveI : LocallyPathConnectedSpace Sr := (isOpen_strip _ _).locallyPathConnectedSpace
  have hfm : ∀ z : Sr, Φ (exp z) ∈ annulus s₁ s₂ := fun z =>
    hm ((exp_mem_annulus_iff hr hr₂ z).2 z.2)
  let f : C(Sr, annulus s₁ s₂) := ⟨fun z => ⟨Φ (exp z), hfm z⟩, by
    refine Continuous.subtype_mk ?_ _
    exact hΦ.comp_continuous (continuous_exp.comp continuous_subtype_val)
      fun z => (exp_mem_annulus_iff hr hr₂ z).2 z.2⟩
  obtain ⟨z₀, hz₀⟩ := hne
  set w₀ := Φ (exp z₀)
  have hw₀ : w₀ ∈ annulus s₁ s₂ := hfm ⟨z₀, hz₀⟩
  have hw₀0 : w₀ ≠ 0 := hsub hw₀
  obtain ⟨L, ⟨-, hL⟩, -⟩ := hp.existsUnique_continuousMap_lifts f ⟨z₀, hz₀⟩
    ⟨log w₀, log_mem_strip hs hs₂ hw₀⟩ (by ext; simp [f, exp_log hw₀0, w₀])
  classical
  refine ⟨fun z => if h : z ∈ Sr then (L ⟨z, h⟩ : ℂ) else 0, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_restrict]
    convert continuous_subtype_val.comp L.continuous using 1
    ext z; simp [z.2]
  · intro z hz; simp only [dif_pos hz]; exact (L ⟨z, hz⟩).2
  · intro z hz
    simp only [dif_pos hz]
    have := congrFun hL ⟨z, hz⟩
    simpa [f] using congrArg Subtype.val this

/-- **The shift of a lift.** `F(z + 2πi) = F(z) + 2πi d` for a constant `d ∈ ℤ`. -/
theorem exists_strip_shift {a b : ℝ} {F Φ : ℂ → ℂ}
    (hF : ContinuousOn F (strip a b)) (hFΦ : ∀ z ∈ strip a b, exp (F z) = Φ (exp z))
    (z₀ : ℂ) (hz₀ : z₀ ∈ strip a b) :
    ∃ d : ℤ, ∀ z ∈ strip a b, F (z + 2 * π * I) = F z + d * (2 * π * I) := by
  have hmem : ∀ z ∈ strip a b, z + 2 * π * I ∈ strip a b := fun z hz => by
    simpa using add_int_mul_mem_strip hz 1
  have hint : ∀ z ∈ strip a b, ∃ n : ℤ, F (z + 2 * π * I) - F z = n * (2 * π * I) := by
    intro z hz
    have h : exp (F (z + 2 * π * I)) = exp (F z) := by
      rw [hFΦ _ (hmem z hz), hFΦ z hz, exp_add, exp_two_pi_mul_I, mul_one]
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h
    exact ⟨n, by rw [hn]; ring⟩
  have hc : ContinuousOn (fun z => F (z + 2 * π * I) - F z) (strip a b) :=
    (hF.comp (continuous_id.add continuous_const).continuousOn hmem).sub hF
  obtain ⟨d, hd⟩ := hint z₀ hz₀
  refine ⟨d, fun z hz => ?_⟩
  have := eq_of_mem_zmultiples (convex_strip a b).isPreconnected hc hint hz hz₀
  beta_reduce at this
  rw [← hd, ← this]; ring

/-- Iterated shifts: `F(z + 2πi n) = F(z) + 2πi n d`. -/
theorem strip_shift_int {a b : ℝ} {F : ℂ → ℂ} {d : ℤ}
    (hd : ∀ z ∈ strip a b, F (z + 2 * π * I) = F z + d * (2 * π * I)) (n : ℤ) :
    ∀ z ∈ strip a b, F (z + n * (2 * π * I)) = F z + (n * d : ℤ) * (2 * π * I) := by
  induction n using Int.induction_on with
  | zero => intro z _; simp
  | succ k ih =>
    intro z hz
    have h1 := hd _ (add_int_mul_mem_strip hz k)
    have e : z + (((k : ℤ) + 1 : ℤ) : ℂ) * (2 * π * I) = z + ((k : ℤ) : ℂ) * (2 * π * I) + 2 * π * I := by
      push_cast; ring
    rw [e, h1, ih z hz]; push_cast; ring
  | pred k ih =>
    intro z hz
    have hm : z + ((-(k : ℤ) - 1 : ℤ) : ℂ) * (2 * π * I) ∈ strip a b :=
      add_int_mul_mem_strip hz _
    have h1 := hd _ hm
    have e : z + ((-(k : ℤ) - 1 : ℤ) : ℂ) * (2 * π * I) + 2 * π * I =
        z + ((-(k : ℤ) : ℤ) : ℂ) * (2 * π * I) := by
      push_cast; ring
    rw [e, ih z hz] at h1
    have : F (z + ((-(k : ℤ) - 1 : ℤ) : ℂ) * (2 * π * I)) =
        F z + ((-(k : ℤ) * d : ℤ) : ℂ) * (2 * π * I) - d * (2 * π * I) := by
      rw [h1]; ring
    rw [this]; push_cast; ring

/-- **Homeomorphisms of round annuli move the core circle to ± the core circle.** -/
theorem exists_homotopy_core_of_leftInverse {r₁ r₂ s₁ s₂ : ℝ} (hr : 0 < r₁) (hr' : r₁ < r₂)
    (hs : 0 < s₁) (hs' : s₁ < s₂) {Φ Ψ : ℂ → ℂ} (hΦ : ContinuousOn Φ (annulus r₁ r₂))
    (hΨ : ContinuousOn Ψ (annulus s₁ s₂)) (hΦm : MapsTo Φ (annulus r₁ r₂) (annulus s₁ s₂))
    (hΨm : MapsTo Ψ (annulus s₁ s₂) (annulus r₁ r₂))
    (hinv : ∀ z ∈ annulus r₁ r₂, Ψ (Φ z) = z) :
    ∃ d : ℤ, (d = 1 ∨ d = -1) ∧ ∀ ρ ρ' : ℝ, r₁ < ρ → ρ < r₂ → s₁ < ρ' → ρ' < s₂ →
      ∃ H : C(unitInterval × Circle, ℂ), (∀ p, H p ∈ annulus s₁ s₂) ∧
        (∀ t : Circle, H (0, t) = Φ (ρ * t)) ∧ (∀ t : Circle, H (1, t) = ρ' * (t : ℂ) ^ d) := by
  have hr₂ : 0 < r₂ := hr.trans hr'
  have hs₂ : 0 < s₂ := hs.trans hs'
  set Sr := strip (Real.log r₁) (Real.log r₂)
  set Ss := strip (Real.log s₁) (Real.log s₂)
  set c : ℂ := 2 * π * I
  have hc0 : c ≠ 0 := by simp [c, Real.pi_ne_zero, I_ne_zero]
  obtain ⟨F, hFc, hFm, hFΦ⟩ := exists_strip_lift hr hr' hs hs' hΦ hΦm
  obtain ⟨G, hGc, hGm, hGΨ⟩ := exists_strip_lift hs hs' hr hr' hΨ hΨm
  have hlr := Real.log_lt_log hr hr'
  have hls := Real.log_lt_log hs hs'
  set z₀ : ℂ := (((Real.log r₁ + Real.log r₂) / 2 : ℝ) : ℂ)
  have hz₀ : z₀ ∈ Sr := by
    simp only [z₀, Sr, strip, mem_ofPred_eq, ofReal_re]; constructor <;> linarith
  set w₀ : ℂ := (((Real.log s₁ + Real.log s₂) / 2 : ℝ) : ℂ)
  have hw₀ : w₀ ∈ Ss := by
    simp only [w₀, Ss, strip, mem_ofPred_eq, ofReal_re]; constructor <;> linarith
  obtain ⟨d, hd⟩ := exists_strip_shift hFc hFΦ z₀ hz₀
  obtain ⟨d', hd'⟩ := exists_strip_shift hGc hGΨ w₀ hw₀
  -- `G ∘ F` is a translation
  have hK : ∀ z ∈ Sr, ∃ n : ℤ, G (F z) - z = n * c := by
    intro z hz
    have h : exp (G (F z)) = exp z := by
      rw [hGΨ _ (hFm hz), hFΦ z hz, hinv _ ((exp_mem_annulus_iff hr hr₂ z).2 hz)]
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h
    exact ⟨n, by rw [hn]; ring⟩
  have hKc : ContinuousOn (fun z => G (F z) - z) Sr :=
    (hGc.comp hFc hFm).sub continuousOn_id
  have hz₁ : z₀ + c ∈ Sr := by simpa [c] using add_int_mul_mem_strip hz₀ 1
  have hKeq := eq_of_mem_zmultiples (convex_strip _ _).isPreconnected hKc hK hz₁ hz₀
  beta_reduce at hKeq
  have hGs := strip_shift_int hd' d (F z₀) (hFm hz₀)
  rw [hd z₀ hz₀] at hKeq
  rw [hGs] at hKeq
  have hdd : ((d * d' : ℤ) : ℂ) * c = c := by linear_combination hKeq
  have hdd' : d * d' = 1 := by
    have : ((d * d' : ℤ) : ℂ) = 1 := by
      have := mul_right_cancel₀ hc0 (hdd.trans (one_mul c).symm)
      exact this
    exact_mod_cast this
  refine ⟨d, Int.eq_one_or_neg_one_of_mul_eq_one hdd', ?_⟩
  intro ρ ρ' hρ₁ hρ₂ hρ'₁ hρ'₂
  have hρ : 0 < ρ := hr.trans hρ₁
  have hρ' : 0 < ρ' := hs.trans hρ'₁
  -- the lift of the loop and its periodic part
  have hLmem : ∀ θ : ℝ, (Real.log ρ : ℂ) + θ * I ∈ Sr := fun θ => by
    simp only [Sr, strip, mem_ofPred_eq, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im]
    constructor
    · have := Real.log_lt_log hr hρ₁; linarith
    · have := Real.log_lt_log hρ hρ₂; linarith
  set R : ℝ → ℂ := fun θ => F ((Real.log ρ : ℂ) + θ * I) - d * θ * I
  have hRc : Continuous R := by
    refine Continuous.sub ?_ (by fun_prop)
    exact hFc.comp_continuous (by fun_prop) hLmem
  have hRper : Function.Periodic R (2 * π) := by
    intro θ
    show F _ - _ = F _ - _
    have e : (Real.log ρ : ℂ) + ((θ + 2 * π : ℝ) : ℂ) * I = (Real.log ρ : ℂ) + θ * I + c := by
      simp only [c]; push_cast; ring
    rw [e, hd _ (hLmem θ)]; push_cast; ring
  set Rb : Circle → ℂ := fun t => hRper.lift (AddCircle.homeomorphCircle'.symm t)
  have hRbc : Continuous Rb :=
    (continuous_coinduced_dom.mpr hRc).comp AddCircle.homeomorphCircle'.symm.continuous
  have hRb : ∀ θ : ℝ, Rb (Circle.exp θ) = R θ := fun θ => by
    simp only [Rb]
    rw [← AddCircle.homeomorphCircle'_apply_mk, Homeomorph.symm_apply_apply]
    exact hRper.lift_coe θ
  have hRre : ∀ t : Circle, Real.log s₁ < (Rb t).re ∧ (Rb t).re < Real.log s₂ := by
    intro t
    rw [← Circle.exp_arg t, hRb]
    have := hFm (hLmem (arg t))
    simpa [R, Ss, strip, mul_re, I_re, I_im] using this
  -- the homotopy
  have hcore : Continuous fun p : unitInterval × Circle =>
      ((1 - (p.1 : ℝ) : ℝ) : ℂ) * Rb p.2 + ((p.1 : ℝ) : ℂ) * (Real.log ρ' : ℂ) := by
    fun_prop
  refine ⟨⟨fun p => exp (((1 - (p.1 : ℝ) : ℝ) : ℂ) * Rb p.2 + ((p.1 : ℝ) : ℂ) * (Real.log ρ' : ℂ))
      * (p.2 : ℂ) ^ d, ?_⟩, ?_, ?_, ?_⟩
  · refine (continuous_exp.comp hcore).mul ?_
    exact (continuous_subtype_val.comp continuous_snd).zpow₀ d fun p =>
      Or.inl (Circle.coe_ne_zero p.2)
  · rintro ⟨s, t⟩
    have h0 := unitInterval.nonneg s
    have h1 := unitInterval.le_one s
    have hlog₁ := Real.log_lt_log hs hρ'₁
    have hlog₂ := Real.log_lt_log hρ' hρ'₂
    obtain ⟨ha, hb⟩ := hRre t
    set x : ℝ := (1 - (s : ℝ)) * (Rb t).re + (s : ℝ) * Real.log ρ'
    have h1' : 0 ≤ 1 - (s : ℝ) := sub_nonneg.2 h1
    have e1 := mul_le_mul_of_nonneg_left
      (min_le_left ((Rb t).re - Real.log s₁) (Real.log ρ' - Real.log s₁)) h1'
    have e2 := mul_le_mul_of_nonneg_left
      (min_le_right ((Rb t).re - Real.log s₁) (Real.log ρ' - Real.log s₁)) h0
    have e3 := mul_le_mul_of_nonneg_left
      (min_le_left (Real.log s₂ - (Rb t).re) (Real.log s₂ - Real.log ρ')) h1'
    have e4 := mul_le_mul_of_nonneg_left
      (min_le_right (Real.log s₂ - (Rb t).re) (Real.log s₂ - Real.log ρ')) h0
    have m1 : 0 < min ((Rb t).re - Real.log s₁) (Real.log ρ' - Real.log s₁) :=
      lt_min (by linarith) (by linarith)
    have m2 : 0 < min (Real.log s₂ - (Rb t).re) (Real.log s₂ - Real.log ρ') :=
      lt_min (by linarith) (by linarith)
    have hx₁ : Real.log s₁ < x := by simp only [x]; nlinarith
    have hx₂ : x < Real.log s₂ := by simp only [x]; nlinarith
    simp only [ContinuousMap.coe_mk]
    change s₁ < ‖_‖ ∧ ‖_‖ < s₂
    rw [norm_mul, norm_zpow, Circle.norm_coe, one_zpow, mul_one, Complex.norm_exp]
    have hre : (((1 - (s : ℝ) : ℝ) : ℂ) * Rb t + ((s : ℝ) : ℂ) * (Real.log ρ' : ℂ)).re = x := by
      simp [x, mul_re]
    rw [hre]
    constructor
    · rw [← Real.exp_log hs]; exact Real.exp_lt_exp.2 hx₁
    · rw [← Real.exp_log hs₂]; exact Real.exp_lt_exp.2 hx₂
  · intro t
    simp only [ContinuousMap.coe_mk, Set.Icc.coe_zero, sub_zero, ofReal_one, one_mul, ofReal_zero,
      zero_mul, add_zero]
    rw [← Circle.exp_arg t, hRb]
    simp only [R, Circle.coe_exp]
    rw [exp_sub, hFΦ _ (hLmem _), exp_add, ← ofReal_exp, Real.exp_log hρ,
      ← exp_int_mul]
    have : cexp (↑d * (↑(arg t) * I)) = cexp (↑d * ↑(arg t) * I) := by ring_nf
    rw [this, div_mul_cancel₀ _ (exp_ne_zero _)]
  · intro t
    simp only [ContinuousMap.coe_mk, Set.Icc.coe_one, sub_self, ofReal_zero, zero_mul, ofReal_one,
      one_mul, zero_add]
    rw [← ofReal_exp, Real.exp_log hρ']

end Thurston
