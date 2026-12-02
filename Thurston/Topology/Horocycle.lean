module

public import Thurston.Topology.Horoball
public import Thurston.Topology.PeriodicLift

@[expose] public section

/-! # Horocycle loops of a parabolic deck element

Setting: `γ` is a loop in `X ∖ A` with periodic lift `Γ` and deck element `G`
(`Γ(s+1) = G(Γ s)`). In Cayley coordinates `M = cayleyAt ζ - x`, `G` is the translation `M ∘ G = M + t`.

* `cayleyInv ζ x`: the inverse `v ↦ ζ (v + x - i) / (v + x + i)` of `M`, from `ℍ` onto the disc.
* `IsHoloDiscCover.exists_horocycle_homotopic`: for every height `h > 0`, `γ` is freely homotopic
  in `X ∖ A` to the horocycle loop `e^{2πis} ↦ π (M⁻¹(i h + t s))`. The homotopy is the straight
  line in `ℍ` from `M ∘ Γ` to the horizontal line at height `h`. Both shift by `t` under
  `s ↦ s + 1`, so after `π` the homotopy is periodic and descends to the circle along the
  quotient map `id × Circle.exp`.

With `horoball_avoids_compact`, high horocycle loops leave every compact core. This is the next
step of "parabolic ⇒ peripheral".
-/

open Set Metric Complex TauCeti

noncomputable section

namespace Thurston

/-- The inverse of the Cayley chart `cayleyAt ζ - x`. -/
def cayleyInv (ζ : ℂ) (x : ℝ) (v : ℂ) : ℂ := ζ * (v + x - I) / (v + x + I)

variable {ζ : ℂ} {x : ℝ}

theorem add_I_ne_zero_of_im_pos {u : ℂ} (hu : 0 < u.im) : u + I ≠ 0 := by
  intro h; have := congrArg Complex.im h; simp at this; linarith

theorem norm_cayleyInv_lt (hζ : ‖ζ‖ = 1) {v : ℂ} (hv : 0 < v.im) : ‖cayleyInv ζ x v‖ < 1 := by
  set u := v + (x : ℂ) with hu
  have hui : 0 < u.im := by simp [hu, hv]
  have hne := add_I_ne_zero_of_im_pos hui
  rw [cayleyInv, ← hu, norm_div, norm_mul, hζ, one_mul, div_lt_one (norm_pos_iff.2 hne)]
  have h1 : ‖u - I‖ ^ 2 < ‖u + I‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
    simp only [sub_re, sub_im, add_re, add_im, I_re, I_im]
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h1

theorem cayleyAt_cayleyInv (hζ : ‖ζ‖ = 1) {v : ℂ} (hv : 0 < v.im) :
    cayleyAt ζ (cayleyInv ζ x v) - x = v := by
  have hζ0 : ζ ≠ 0 := by rintro rfl; simp at hζ
  set u := v + (x : ℂ) with hu
  have hui : 0 < u.im := by simp [hu, hv]
  have hne := add_I_ne_zero_of_im_pos hui
  rw [cayleyInv, ← hu, cayleyAt]
  have hden : ζ - ζ * (u - I) / (u + I) = ζ * (2 * I) / (u + I) := by field_simp; ring
  rw [hden, sub_eq_iff_eq_add, ← hu]
  field_simp
  ring

theorem cayleyInv_cayleyAt (hζ : ‖ζ‖ = 1) {z : ℂ} (hz : ‖z‖ < 1) :
    cayleyInv ζ x (cayleyAt ζ z - x) = z := by
  have hζ0 : ζ ≠ 0 := by rintro rfl; simp at hζ
  have hzζ := sub_ne_zero_of_norm hζ hz
  rw [cayleyInv, sub_add_cancel, cayleyAt]
  have h1 : I * (ζ + z) / (ζ - z) + I = I * (2 * ζ) / (ζ - z) := by field_simp; ring
  have h2 : I * (ζ + z) / (ζ - z) - I = I * (2 * z) / (ζ - z) := by field_simp; ring
  rw [h1, h2]
  field_simp

theorem continuousOn_cayleyInv : ContinuousOn (cayleyInv ζ x) {v : ℂ | 0 < v.im} := by
  intro v hv
  have hne : v + x + I ≠ 0 := add_I_ne_zero_of_im_pos (by simpa using hv)
  exact (((continuous_const.mul ((continuous_id.add continuous_const).sub
    continuous_const)).continuousAt).div ((continuous_id.add continuous_const).add
      continuous_const).continuousAt hne).continuousWithinAt

theorem continuous_cayleyAt_disc (hζ : ‖ζ‖ = 1) (Γ : C(ℝ, ball (0 : ℂ) 1)) :
    Continuous fun s => cayleyAt ζ (Γ s) := by
  refine continuous_iff_continuousAt.2 fun s => ?_
  have hd := cayleyAt_differentiableAt (sub_ne_zero_of_norm hζ (mem_ball_zero_iff.1 (Γ s).2))
  exact ContinuousAt.comp (f := fun s => (Γ s : ℂ)) hd.continuousAt
    (continuous_subtype_val.comp Γ.continuous).continuousAt

namespace MS.IsHoloDiscCover

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {A : Set X} {π : ℂ → X}

/-- **An essential loop is homotopic to every horocycle loop of its parabolic deck element.** -/
theorem exists_horocycle_homotopic (hπ : IsHoloDiscCover A π) (γ : C(Circle, (Aᶜ : Set X)))
    (Γ : C(ℝ, ball (0 : ℂ) 1)) (hΓ : ∀ s, π (Γ s) = γ (Circle.exp (2 * Real.pi * s)))
    {G : ℂ → ℂ} (hGd : ∀ z : ℂ, ‖z‖ < 1 → ‖G z‖ < 1) (hGπ : ∀ z : ℂ, ‖z‖ < 1 → π (G z) = π z)
    (hGΓ : ∀ s, (Γ (s + 1) : ℂ) = G (Γ s)) {t : ℝ} (hζ : ‖ζ‖ = 1)
    (hM : ∀ z : ℂ, ‖z‖ < 1 → cayleyAt ζ (G z) - x = cayleyAt ζ z - x + t) {h : ℝ}
    (hh : 0 < h) :
    ∃ c : C(Circle, (Aᶜ : Set X)), c.Homotopic γ ∧
      ∀ s : ℝ, (c (Circle.exp (2 * Real.pi * s)) : X) = π (cayleyInv ζ x (I * h + t * s)) := by
  have hΓd : ∀ s, ‖(Γ s : ℂ)‖ < 1 := fun s => mem_ball_zero_iff.1 (Γ s).2
  -- the two ends of the homotopy in `ℍ`
  set f₀ : ℝ → ℂ := fun s => cayleyAt ζ (Γ s) - x with hf₀
  set f₁ : ℝ → ℂ := fun s => I * h + t * s with hf₁
  set F : ℝ → ℝ → ℂ := fun u s => (1 - u) * f₀ s + u * f₁ s with hF
  have hf₀c : Continuous f₀ := (continuous_cayleyAt_disc hζ Γ).sub continuous_const
  have hFc : Continuous fun p : ℝ × ℝ => F p.1 p.2 := by
    simp only [hF, hf₁]
    exact ((continuous_const.sub (continuous_ofReal.comp continuous_fst)).mul
      (hf₀c.comp continuous_snd)).add ((continuous_ofReal.comp continuous_fst).mul
        (continuous_const.add (continuous_const.mul (continuous_ofReal.comp continuous_snd))))
  have hFim : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s, 0 < (F u s).im := fun u hu s => by
    have h0 : 0 < (f₀ s).im := cayleyAt_sub_im_pos hζ (hΓd s) x
    have e : (F u s).im = (1 - u) * (f₀ s).im + u * h := by
      simp only [hF, hf₁, add_im, mul_im, sub_re, sub_im, one_re, one_im, ofReal_re, ofReal_im,
        I_re, I_im]
      ring
    rw [e]
    rcases eq_or_lt_of_le hu.2 with h' | h'
    · subst h'; simpa using hh
    · nlinarith [hu.1]
  -- translation equivariance
  have hf₀s : ∀ s, f₀ (s + 1) = f₀ s + t := fun s => by
    simp only [hf₀]; rw [hGΓ, hM _ (hΓd s)]
  have hFs : ∀ u s, F u (s + 1) = F u s + t := fun u s => by
    simp only [hF, hf₁, hf₀s]; push_cast; ring
  have hGinv : ∀ v : ℂ, 0 < v.im → π (cayleyInv ζ x (v + t)) = π (cayleyInv ζ x v) := by
    intro v hv
    have hz := norm_cayleyInv_lt (x := x) hζ hv
    have : cayleyInv ζ x (v + t) = G (cayleyInv ζ x v) := by
      rw [← cayleyAt_cayleyInv (x := x) hζ hv, ← hM _ hz, cayleyInv_cayleyAt hζ (hGd _ hz),
        cayleyAt_cayleyInv hζ hv]
    rw [this, hGπ _ hz]
  -- the homotopy on `[0,1] × ℝ`, in the angle variable `θ = 2πs`
  let Hℝ : C(unitInterval × ℝ, (Aᶜ : Set X)) :=
    ⟨fun p => ⟨π (cayleyInv ζ x (F p.1 (p.2 / (2 * Real.pi)))), hπ.not_mem _
      (norm_cayleyInv_lt hζ (hFim _ p.1.2 _))⟩, by
      refine Continuous.subtype_mk ?_ _
      refine hπ.continuousOn_ball.comp_continuous ?_ fun p =>
        mem_ball_zero_iff.2 (norm_cayleyInv_lt hζ (hFim _ p.1.2 _))
      exact continuousOn_cayleyInv.comp_continuous
        (hFc.comp (by fun_prop : Continuous fun p : unitInterval × ℝ =>
          ((p.1 : ℝ), p.2 / (2 * Real.pi)))) fun p => hFim _ p.1.2 _⟩
  have hshift : ∀ (u : unitInterval) (s : ℝ),
      π (cayleyInv ζ x (F u (s + 1))) = π (cayleyInv ζ x (F u s)) := fun u s => by
    rw [hFs, hGinv _ (hFim _ u.2 _)]
  have hint : ∀ (u : unitInterval) (s : ℝ) (m : ℤ),
      π (cayleyInv ζ x (F u (s + m))) = π (cayleyInv ζ x (F u s)) := by
    intro u s m
    have hP : Function.Periodic (fun s => π (cayleyInv ζ x (F u s))) 1 := hshift u
    simpa using hP.int_mul m s
  have hper : ∀ (u : unitInterval) (θ : ℝ) (m : ℤ),
      Hℝ (u, θ + m * (2 * Real.pi)) = Hℝ (u, θ) := by
    intro u θ m
    apply Subtype.ext
    show π (cayleyInv ζ x (F u ((θ + m * (2 * Real.pi)) / (2 * Real.pi)))) =
      π (cayleyInv ζ x (F u (θ / (2 * Real.pi))))
    have hθ : (θ + m * (2 * Real.pi)) / (2 * Real.pi) = θ / (2 * Real.pi) + m := by
      field_simp
    rw [hθ, hint]
  -- descend along `id × Circle.exp`
  let qm : C(unitInterval × ℝ, unitInterval × Circle) :=
    ⟨Prod.map id Circle.exp, continuous_id.prodMap Circle.isCoveringMap_exp.continuous⟩
  have hq : Topology.IsQuotientMap qm :=
    IsOpenMap.isQuotientMap
      (IsOpenMap.id.prodMap Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap)
      (continuous_id.prodMap Circle.isCoveringMap_exp.continuous)
      (Function.surjective_id.prodMap fun c => ⟨_, Circle.exp_arg c⟩)
  have hfac : Function.FactorsThrough Hℝ qm := by
    rintro ⟨u, θ⟩ ⟨u', θ'⟩ heq
    simp only [qm, ContinuousMap.coe_mk, Prod.map, Prod.mk.injEq, id] at heq
    obtain ⟨rfl, he⟩ := heq
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he
    rw [hm]; exact hper u θ' m
  let Φ := hq.lift Hℝ hfac
  have hΦ : ∀ u θ, Φ (u, Circle.exp θ) = Hℝ (u, θ) := fun u θ =>
    DFunLike.congr_fun (hq.lift_comp Hℝ hfac) (u, θ)
  let c : C(Circle, (Aᶜ : Set X)) := ⟨fun e => Φ (1, e), by fun_prop⟩
  have h0 : ∀ e, Φ (0, e) = γ e := fun e => by
    obtain ⟨θ, rfl⟩ : ∃ θ, Circle.exp θ = e := ⟨_, Circle.exp_arg e⟩
    rw [hΦ]
    apply Subtype.ext
    show π (cayleyInv ζ x (F 0 (θ / (2 * Real.pi)))) = _
    have : F 0 (θ / (2 * Real.pi)) = f₀ (θ / (2 * Real.pi)) := by simp [hF]
    rw [this, hf₀, cayleyInv_cayleyAt hζ (hΓd _), hΓ]
    congr 3; field_simp
  let H : γ.Homotopy c :=
    { toContinuousMap := Φ
      map_zero_left := h0
      map_one_left := fun e => rfl }
  refine ⟨c, ⟨H.symm⟩, fun s => ?_⟩
  show (Φ (1, Circle.exp (2 * Real.pi * s)) : X) = _
  rw [hΦ]
  show π (cayleyInv ζ x (F 1 (2 * Real.pi * s / (2 * Real.pi)))) = _
  congr 2
  simp only [hF, hf₁]
  field_simp
  push_cast; ring

end MS.IsHoloDiscCover

end Thurston
