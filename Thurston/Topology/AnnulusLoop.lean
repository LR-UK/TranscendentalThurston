module

public import Thurston.Topology.Parabolic
public import Thurston.Modulus.HalfPlaneQuotient
public import Thurston.Topology.NullhomotopicLift

@[expose] public section

/-! # The image of an essential nonperipheral simple loop in its round annular cover

Let `X` be compact, `A` finite and `π` a disc cover of `X ∖ A`. For an essential, nonperipheral
loop `γ` the deck element is a dilation `M ∘ G = k M` in Cayley coordinates
(`exists_dilation_normal_form`). Put `ℓ = |log k|`. The quotient map `hqMap ℓ` identifies
`ℍ / ⟨z ↦ kz⟩` with the round annulus `dilAnnulus ℓ`.

**Theorem** (`exists_annulus_jordan_loop`). The lift `s ↦ hqMap ℓ (M (Γ s))` is `1`-periodic and
descends to a loop `α̂` on the circle in `dilAnnulus ℓ`. If `γ` is simple, `α̂` is injective, so
its image is a Jordan curve. Indeed, equal values give `M(Γ s) = k^j M(Γ s')` (`hqMap_eq_iff`),
hence `Γ s = Γ (s' + j)`, hence `γ(e^{2πis}) = γ(e^{2πis'})`.

This is the closed lift of `α` to the annular cover in band route A (`docs/BAND-PLAN.md`).
-/

open Set Metric Complex Topology TauCeti

noncomputable section

namespace Thurston

theorem continuousAt_hqMap {ℓ : ℝ} {z : ℂ} (hz : 0 < z.im) : ContinuousAt (hqMap ℓ) z := by
  have hslit : z ∈ slitPlane := Or.inr hz.ne'
  unfold hqMap
  exact (continuous_exp.continuousAt).comp
    ((continuousAt_const.mul (continuousAt_clog hslit)).div_const _)

namespace MS.IsHoloDiscCover

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {A : Set X} {π : ℂ → X}

/-- Integer shifts of a lift whose deck element is the dilation `M ∘ G = k M`. -/
theorem cayleyAt_shift_int {Γ : C(ℝ, ball (0 : ℂ) 1)} {G : ℂ → ℂ}
    (hGΓ : ∀ s, (Γ (s + 1) : ℂ) = G (Γ s)) {ζ : ℂ} {x k : ℝ} (hk : 0 < k)
    (hkM : ∀ z : ℂ, ‖z‖ < 1 → cayleyAt ζ (G z) - x = k * (cayleyAt ζ z - x)) (s : ℝ) (j : ℤ) :
    cayleyAt ζ (Γ (s + j)) - x = (k : ℂ) ^ j * (cayleyAt ζ (Γ s) - x) := by
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hΓd : ∀ s, ‖(Γ s : ℂ)‖ < 1 := fun s => mem_ball_zero_iff.1 (Γ s).2
  have hstep : ∀ s, cayleyAt ζ (Γ (s + 1)) - x = k * (cayleyAt ζ (Γ s) - x) := fun s => by
    rw [hGΓ, hkM _ (hΓd s)]
  have hnat : ∀ (s : ℝ) (n : ℕ),
      cayleyAt ζ (Γ (s + n)) - x = (k : ℂ) ^ n * (cayleyAt ζ (Γ s) - x) := by
    intro s n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show s + ((n + 1 : ℕ) : ℝ) = (s + n) + 1 by push_cast; ring, hstep, ih, pow_succ]
      ring
  rcases j.eq_nat_or_neg with ⟨n, rfl | rfl⟩
  · simpa using hnat s n
  · have h := hnat (s - n) n
    rw [sub_add_cancel] at h
    rw [zpow_neg, zpow_natCast, show s + ((-(n : ℤ) : ℤ) : ℝ) = s - n by push_cast; ring, h]
    field_simp

/-- **The closed lift of an essential nonperipheral simple loop to its round annular cover is a
Jordan curve.** -/
theorem exists_annulus_jordan_loop [T2Space X] [CompactSpace X] (hA : A.Finite)
    (hπ : IsHoloDiscCover A π) (γ : C(Circle, (Aᶜ : Set X))) (hess : IsEssentialLoop γ)
    (hnp : ¬ ∃ a ∈ A, ∀ U ∈ 𝓝 a, ∃ γ' : C(Circle, (Aᶜ : Set X)), γ'.Homotopic γ ∧
      ∀ θ, (γ' θ : X) ∈ U)
    (hs : IsSimpleLoop γ) (w₀ : ball (0 : ℂ) 1) (hw₀ : π w₀ = γ 1) :
    ∃ ℓ > 0, ∃ α : C(Circle, ℂ), (∀ θ, α θ ∈ dilAnnulus ℓ) ∧ Function.Injective α ∧
      IsJordanCurve (range α) := by
  obtain ⟨Γ, -, hΓ, G, hG, hGπ, hGΓ, ζ, hζ, x, k, hk, hk1, hkM⟩ :=
    hπ.exists_dilation_normal_form hA γ hess hnp w₀ hw₀
  have hΓd : ∀ s, ‖(Γ s : ℂ)‖ < 1 := fun s => mem_ball_zero_iff.1 (Γ s).2
  have hL0 : Real.log k ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hk hk1
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = |Real.log k| := ⟨_, rfl⟩
  have hℓpos : 0 < ℓ := hℓ ▸ abs_pos.2 hL0
  -- `k = exp(σ ℓ)` with `σ = ±1`
  obtain ⟨σ, hσ, hLσ⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ Real.log k = σ * ℓ := by
    rcases lt_or_gt_of_ne hL0 with h | h
    · exact ⟨-1, Or.inr rfl, by rw [hℓ, abs_of_neg h]; push_cast; ring⟩
    · exact ⟨1, Or.inl rfl, by rw [hℓ, abs_of_pos h]; push_cast; ring⟩
  have hkσ : (k : ℂ) = exp (σ * ℓ) := by
    have : (k : ℂ) = ((Real.exp (Real.log k) : ℝ) : ℂ) := by rw [Real.exp_log hk]
    rw [this, ofReal_exp, hLσ]; push_cast; ring_nf
  -- the lift in `ℍ`
  obtain ⟨f₀, hf₀⟩ : ∃ f : ℝ → ℂ, f = fun s => cayleyAt ζ (Γ s) - x := ⟨_, rfl⟩
  have hf₀im : ∀ s, 0 < (f₀ s).im := fun s => by
    rw [hf₀]; exact cayleyAt_sub_im_pos hζ (hΓd s) x
  have hf₀c : Continuous f₀ := hf₀ ▸ (continuous_cayleyAt_disc hζ Γ).sub continuous_const
  have hshift : ∀ s (j : ℤ), f₀ (s + j) = (k : ℂ) ^ j * f₀ s := fun s j => by
    rw [hf₀]; exact cayleyAt_shift_int hGΓ hk hkM s j
  have hper1 : ∀ s, hqMap ℓ (f₀ (s + 1)) = hqMap ℓ (f₀ s) := fun s => by
    have := hshift s 1
    simp only [Int.cast_one, zpow_one] at this
    rw [this, hkσ, hqMap_dilate hℓpos σ (ne_zero_of_mem_upperHalf' (hf₀im s))]
  have hP : Function.Periodic (fun s => hqMap ℓ (f₀ s)) 1 := hper1
  -- descend along `Circle.exp`
  have hq : Topology.IsQuotientMap Circle.exp :=
    Circle.isCoveringMap_exp.isQuotientMap (fun c => ⟨_, Circle.exp_arg c⟩)
  have hgc : Continuous fun θ : ℝ => hqMap ℓ (f₀ (θ / (2 * Real.pi))) := by
    refine continuous_iff_continuousAt.2 fun θ => ?_
    exact ContinuousAt.comp (g := hqMap ℓ) (f := fun θ : ℝ => f₀ (θ / (2 * Real.pi)))
      (continuousAt_hqMap (hf₀im _)) (hf₀c.comp (continuous_id.div_const _)).continuousAt
  let g : C(ℝ, ℂ) := ⟨fun θ => hqMap ℓ (f₀ (θ / (2 * Real.pi))), hgc⟩
  have hfac : Function.FactorsThrough g Circle.exp := fun a b hab => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hab
    show hqMap ℓ (f₀ (a / (2 * Real.pi))) = hqMap ℓ (f₀ (b / (2 * Real.pi)))
    have : a / (2 * Real.pi) = b / (2 * Real.pi) + m := by rw [hm]; field_simp
    rw [this]; simpa using hP.int_mul m (b / (2 * Real.pi))
  let α := hq.lift g hfac
  have hα : ∀ s : ℝ, α (Circle.exp (2 * Real.pi * s)) = hqMap ℓ (f₀ s) := fun s => by
    have := DFunLike.congr_fun (hq.lift_comp g hfac) (2 * Real.pi * s)
    rw [ContinuousMap.comp_apply] at this
    rw [this]
    show hqMap ℓ (f₀ (2 * Real.pi * s / (2 * Real.pi))) = _
    rw [mul_div_cancel_left₀ _ (by positivity)]
  have hcover : ∀ θ : Circle, ∃ s : ℝ, Circle.exp (2 * Real.pi * s) = θ := fun θ =>
    ⟨Complex.arg θ / (2 * Real.pi), by
      rw [mul_div_cancel₀ _ (by positivity)]; exact Circle.exp_arg θ⟩
  have hmem : ∀ θ, α θ ∈ dilAnnulus ℓ := fun θ => by
    obtain ⟨s, rfl⟩ := hcover θ
    rw [hα]; exact hqMap_mem hℓpos (hf₀im s)
  have hinj : Function.Injective α := by
    intro θ θ' h
    obtain ⟨s, rfl⟩ := hcover θ
    obtain ⟨s', rfl⟩ := hcover θ'
    rw [hα, hα] at h
    obtain ⟨m, hm⟩ := hqMap_eq_iff hℓpos (ne_zero_of_mem_upperHalf' (hf₀im s))
      (ne_zero_of_mem_upperHalf' (hf₀im s')) h
    -- `exp (m ℓ) = k ^ (σ m)`
    have hexp : exp (m * ℓ) = (k : ℂ) ^ (σ * m) := by
      rw [hkσ, ← exp_int_mul]
      congr 1
      rcases hσ with rfl | rfl <;> push_cast <;> ring
    rw [hexp, ← hshift] at hm
    -- equal lifts give equal points of the loop
    have hΓeq : (Γ s : ℂ) = Γ (s' + (σ * m : ℤ)) := by
      have h1 := hm
      simp only [hf₀, sub_left_inj] at h1
      exact cayleyAt_injOn hζ (mem_ball_zero_iff.2 (hΓd _)) (mem_ball_zero_iff.2 (hΓd _)) h1
    have hγ : γ (Circle.exp (2 * Real.pi * s)) = γ (Circle.exp (2 * Real.pi * s')) := by
      apply Subtype.ext
      have hp : Circle.exp (2 * Real.pi * (s' + ((σ * m : ℤ) : ℝ))) =
          Circle.exp (2 * Real.pi * s') := by
        rw [mul_add, mul_comm (2 * Real.pi) ((σ * m : ℤ) : ℝ)]
        exact (Circle.periodic_exp.int_mul (σ * m)) _
      rw [← hΓ s, hΓeq, hΓ, hp]
    exact hs hγ
  exact ⟨ℓ, hℓpos, α, hmem, hinj, isJordanCurve_range α.continuous hinj⟩

end MS.IsHoloDiscCover

end Thurston
