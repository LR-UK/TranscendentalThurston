module

public import Thurston.Topology.AnnulusLoop
public import Thurston.Topology.HomotopicLift

@[expose] public section

/-! # Two disjoint homotopic curves in one round annular cover

Fix a dilation deck element `G` with `M ∘ G = k M` in Cayley coordinates `M = cayleyAt ζ - x`, and
put `ℓ = |log k|`. For any loop `γ` with a periodic lift `Γ` with deck element `G`:

* `exists_shift_of_hqMap_eq`: if `hqMap ℓ (M(Γ₁ s)) = hqMap ℓ (M(Γ₂ s'))` for two such lifts, then
  `Γ₁ s = Γ₂ (s' + j)` for some integer `j`.
* `exists_annulus_loop_of_dilation`: `s ↦ hqMap ℓ (M(Γ s))` descends to a loop `α̂` in
  `dilAnnulus ℓ`, injective if `γ` is simple.
* `annulus_loops_disjoint`: loops with disjoint images in `X` have disjoint annulus loops.

With `exists_periodic_lift_of_homotopic`, two disjoint, freely homotopic, essential, nonperipheral
simple curves give disjoint Jordan curves in the same round annulus. This is the input to the
ring region of band route A (`isDoublyConnected_ringRegion`).
-/

open Set Metric Complex Topology TauCeti

noncomputable section

namespace Thurston.MS.IsHoloDiscCover

variable {X : Type*} [TopologicalSpace X] {π : ℂ → X}

/-- `k = exp(σ |log k|)` with `σ = ±1`. -/
theorem exists_sign_exp {k : ℝ} (hk : 0 < k) (hk1 : k ≠ 1) :
    ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ (k : ℂ) = exp (σ * |Real.log k|) := by
  have hL0 : Real.log k ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hk hk1
  have hk' : (k : ℂ) = exp (Real.log k) := by
    rw [← ofReal_exp, Real.exp_log hk]
  rcases lt_or_gt_of_ne hL0 with h | h
  · refine ⟨-1, Or.inr rfl, ?_⟩
    rw [hk', abs_of_neg h]; push_cast; ring_nf
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [hk', abs_of_pos h]; push_cast; ring_nf

/-- **Equal annulus values force an integer shift of the lifts.** -/
theorem exists_shift_of_hqMap_eq {Γ₁ Γ₂ : C(ℝ, ball (0 : ℂ) 1)} {G : ℂ → ℂ}
    (hG₁ : ∀ s, (Γ₁ (s + 1) : ℂ) = G (Γ₁ s)) (hG₂ : ∀ s, (Γ₂ (s + 1) : ℂ) = G (Γ₂ s))
    {ζ : ℂ} {x k : ℝ} (hζ : ‖ζ‖ = 1) (hk : 0 < k) (hk1 : k ≠ 1)
    (hkM : ∀ z : ℂ, ‖z‖ < 1 → cayleyAt ζ (G z) - x = k * (cayleyAt ζ z - x)) {s s' : ℝ}
    (h : hqMap |Real.log k| (cayleyAt ζ (Γ₁ s) - x) =
      hqMap |Real.log k| (cayleyAt ζ (Γ₂ s') - x)) :
    ∃ j : ℤ, (Γ₁ s : ℂ) = Γ₂ (s' + j) := by
  have hℓpos : 0 < |Real.log k| := abs_pos.2 (Real.log_ne_zero_of_pos_of_ne_one hk hk1)
  obtain ⟨σ, hσ, hkσ⟩ := exists_sign_exp hk hk1
  have hd : ∀ (Γ : C(ℝ, ball (0 : ℂ) 1)) s, ‖(Γ s : ℂ)‖ < 1 :=
    fun Γ s => mem_ball_zero_iff.1 (Γ s).2
  obtain ⟨m, hm⟩ := hqMap_eq_iff hℓpos
    (ne_zero_of_mem_upperHalf' (cayleyAt_sub_im_pos hζ (hd Γ₁ s) x))
    (ne_zero_of_mem_upperHalf' (cayleyAt_sub_im_pos hζ (hd Γ₂ s') x)) h
  have hexp : exp (m * |Real.log k|) = (k : ℂ) ^ (σ * m) := by
    rw [hkσ, ← exp_int_mul]
    congr 1
    rcases hσ with rfl | rfl <;> push_cast <;> ring
  rw [hexp, ← cayleyAt_shift_int hG₂ hk hkM, sub_left_inj] at hm
  exact ⟨σ * m, cayleyAt_injOn hζ (mem_ball_zero_iff.2 (hd _ _)) (mem_ball_zero_iff.2 (hd _ _)) hm⟩

/-- **The annulus loop of a lift with a dilation deck element.** -/
theorem exists_annulus_loop_of_dilation {A : Set X} (γ : C(Circle, (Aᶜ : Set X)))
    (Γ : C(ℝ, ball (0 : ℂ) 1)) (hΓ : ∀ s, π (Γ s) = γ (Circle.exp (2 * Real.pi * s)))
    {G : ℂ → ℂ} (hGΓ : ∀ s, (Γ (s + 1) : ℂ) = G (Γ s)) {ζ : ℂ} {x k : ℝ} (hζ : ‖ζ‖ = 1)
    (hk : 0 < k) (hk1 : k ≠ 1)
    (hkM : ∀ z : ℂ, ‖z‖ < 1 → cayleyAt ζ (G z) - x = k * (cayleyAt ζ z - x)) :
    ∃ α : C(Circle, ℂ),
      (∀ s : ℝ, α (Circle.exp (2 * Real.pi * s)) = hqMap |Real.log k| (cayleyAt ζ (Γ s) - x)) ∧
      (∀ θ, α θ ∈ dilAnnulus |Real.log k|) ∧ (IsSimpleLoop γ → Function.Injective α) := by
  have hΓd : ∀ s, ‖(Γ s : ℂ)‖ < 1 := fun s => mem_ball_zero_iff.1 (Γ s).2
  have hℓpos : 0 < |Real.log k| := abs_pos.2 (Real.log_ne_zero_of_pos_of_ne_one hk hk1)
  obtain ⟨σ, -, hkσ⟩ := exists_sign_exp hk hk1
  obtain ⟨f₀, hf₀⟩ : ∃ f : ℝ → ℂ, f = fun s => cayleyAt ζ (Γ s) - x := ⟨_, rfl⟩
  have hf₀im : ∀ s, 0 < (f₀ s).im := fun s => by
    rw [hf₀]; exact cayleyAt_sub_im_pos hζ (hΓd s) x
  have hf₀c : Continuous f₀ := hf₀ ▸ (continuous_cayleyAt_disc hζ Γ).sub continuous_const
  have hP : Function.Periodic (fun s => hqMap |Real.log k| (f₀ s)) 1 := fun s => by
    have := cayleyAt_shift_int hGΓ hk hkM s 1
    simp only [Int.cast_one, zpow_one] at this
    show hqMap _ (f₀ (s + 1)) = hqMap _ (f₀ s)
    rw [hf₀]; simp only
    rw [this, hkσ, hqMap_dilate hℓpos σ (ne_zero_of_mem_upperHalf'
      (cayleyAt_sub_im_pos hζ (hΓd s) x))]
  have hq : Topology.IsQuotientMap Circle.exp :=
    Circle.isCoveringMap_exp.isQuotientMap (fun c => ⟨_, Circle.exp_arg c⟩)
  have hgc : Continuous fun θ : ℝ => hqMap |Real.log k| (f₀ (θ / (2 * Real.pi))) := by
    refine continuous_iff_continuousAt.2 fun θ => ?_
    exact ContinuousAt.comp (g := hqMap |Real.log k|) (f := fun θ : ℝ => f₀ (θ / (2 * Real.pi)))
      (continuousAt_hqMap (hf₀im _)) (hf₀c.comp (continuous_id.div_const _)).continuousAt
  let g : C(ℝ, ℂ) := ⟨fun θ => hqMap |Real.log k| (f₀ (θ / (2 * Real.pi))), hgc⟩
  have hfac : Function.FactorsThrough g Circle.exp := fun a b hab => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hab
    show hqMap _ (f₀ (a / (2 * Real.pi))) = hqMap _ (f₀ (b / (2 * Real.pi)))
    have : a / (2 * Real.pi) = b / (2 * Real.pi) + m := by rw [hm]; field_simp
    rw [this]; simpa using hP.int_mul m (b / (2 * Real.pi))
  let α := hq.lift g hfac
  have hα : ∀ s : ℝ, α (Circle.exp (2 * Real.pi * s)) =
      hqMap |Real.log k| (cayleyAt ζ (Γ s) - x) := fun s => by
    have := DFunLike.congr_fun (hq.lift_comp g hfac) (2 * Real.pi * s)
    rw [ContinuousMap.comp_apply] at this
    rw [this]
    show hqMap _ (f₀ (2 * Real.pi * s / (2 * Real.pi))) = _
    rw [mul_div_cancel_left₀ _ (by positivity), hf₀]
  have hcover : ∀ θ : Circle, ∃ s : ℝ, Circle.exp (2 * Real.pi * s) = θ := fun θ =>
    ⟨Complex.arg θ / (2 * Real.pi), by
      rw [mul_div_cancel₀ _ (by positivity)]; exact Circle.exp_arg θ⟩
  refine ⟨α, hα, fun θ => ?_, fun hs θ θ' h => ?_⟩
  · obtain ⟨s, rfl⟩ := hcover θ
    rw [hα]; exact hqMap_mem hℓpos (cayleyAt_sub_im_pos hζ (hΓd s) x)
  · obtain ⟨s, rfl⟩ := hcover θ
    obtain ⟨s', rfl⟩ := hcover θ'
    rw [hα, hα] at h
    obtain ⟨j, hj⟩ := exists_shift_of_hqMap_eq hGΓ hGΓ hζ hk hk1 hkM h
    apply hs
    apply Subtype.ext
    have hp : Circle.exp (2 * Real.pi * (s' + (j : ℝ))) = Circle.exp (2 * Real.pi * s') := by
      rw [mul_add, mul_comm (2 * Real.pi) (j : ℝ)]
      exact (Circle.periodic_exp.int_mul j) _
    rw [← hΓ s, hj, hΓ, hp]

/-- **Disjoint curves give disjoint annulus loops.** -/
theorem annulus_loops_disjoint {A : Set X} (γ β : C(Circle, (Aᶜ : Set X)))
    (hγβ : ∀ θ θ', (γ θ : X) ≠ β θ')
    (Γ₁ Γ₂ : C(ℝ, ball (0 : ℂ) 1)) (hΓ₁ : ∀ s, π (Γ₁ s) = γ (Circle.exp (2 * Real.pi * s)))
    (hΓ₂ : ∀ s, π (Γ₂ s) = β (Circle.exp (2 * Real.pi * s)))
    {G : ℂ → ℂ} (hG₁ : ∀ s, (Γ₁ (s + 1) : ℂ) = G (Γ₁ s)) (hG₂ : ∀ s, (Γ₂ (s + 1) : ℂ) = G (Γ₂ s))
    {ζ : ℂ} {x k : ℝ} (hζ : ‖ζ‖ = 1) (hk : 0 < k) (hk1 : k ≠ 1)
    (hkM : ∀ z : ℂ, ‖z‖ < 1 → cayleyAt ζ (G z) - x = k * (cayleyAt ζ z - x)) (s s' : ℝ) :
    hqMap |Real.log k| (cayleyAt ζ (Γ₁ s) - x) ≠ hqMap |Real.log k| (cayleyAt ζ (Γ₂ s') - x) := by
  intro h
  obtain ⟨j, hj⟩ := exists_shift_of_hqMap_eq hG₁ hG₂ hζ hk hk1 hkM h
  apply hγβ (Circle.exp (2 * Real.pi * s)) (Circle.exp (2 * Real.pi * (s' + j)))
  rw [← hΓ₁, ← hΓ₂, hj]

end Thurston.MS.IsHoloDiscCover
