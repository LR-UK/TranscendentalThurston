module

public import Thurston.Topology.StripLift

@[expose] public section

/-! # Loops with the same dilation deck element are freely homotopic

Let `γ₁`, `γ₂` be loops in `X ∖ A` with periodic lifts `Γ₁`, `Γ₂` sharing one deck element `G`. In
Cayley coordinates `N = cayleyAt ζ - x`, suppose `G` is the dilation `N ∘ G = kN`.

**Theorem** (`homotopic_of_same_deck`). `γ₁` and `γ₂` are freely homotopic in `X ∖ A`.

**Proof.** In `ℍ`, the straight line from `N(Γ₁ s)` to `N(Γ₂ s)` scales by `k` under `s ↦ s + 1`.
Since `π ∘ N⁻¹` is invariant under the dilation (`pi_dilDeck`), the homotopy
`π(N⁻¹((1-u) N Γ₁ s + u N Γ₂ s))` is `1`-periodic in `s` and descends to the circle along
`id × Circle.exp`. This is the converse of `exists_periodic_lift_of_homotopic`.
-/

open Set Metric Complex Topology

noncomputable section

namespace Thurston.MS.IsHoloDiscCover

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {A : Set X} {π : ℂ → X}

/-- **Loops with the same dilation deck element are freely homotopic.** -/
theorem homotopic_of_same_deck (hπ : IsHoloDiscCover A π) (γ₁ γ₂ : C(Circle, (Aᶜ : Set X)))
    {Γ₁ Γ₂ : C(ℝ, ball (0 : ℂ) 1)}
    (hΓ₁ : ∀ s, π (Γ₁ s) = γ₁ (Circle.exp (2 * Real.pi * s)))
    (hΓ₂ : ∀ s, π (Γ₂ s) = γ₂ (Circle.exp (2 * Real.pi * s))) {G : ℂ → ℂ}
    (hGd : ∀ z : ℂ, ‖z‖ < 1 → ‖G z‖ < 1) (hGπ : ∀ z : ℂ, ‖z‖ < 1 → π (G z) = π z)
    (hGΓ₁ : ∀ s, (Γ₁ (s + 1) : ℂ) = G (Γ₁ s)) (hGΓ₂ : ∀ s, (Γ₂ (s + 1) : ℂ) = G (Γ₂ s))
    {ζ : ℂ} {x k : ℝ} (hζ : ‖ζ‖ = 1) (hk : 0 < k)
    (hkM : ∀ z : ℂ, ‖z‖ < 1 → cayleyAt ζ (G z) - x = k * (cayleyAt ζ z - x)) :
    γ₁.Homotopic γ₂ := by
  have hd₁ : ∀ s, ‖(Γ₁ s : ℂ)‖ < 1 := fun s => mem_ball_zero_iff.1 (Γ₁ s).2
  have hd₂ : ∀ s, ‖(Γ₂ s : ℂ)‖ < 1 := fun s => mem_ball_zero_iff.1 (Γ₂ s).2
  set f₀ : ℝ → ℂ := fun s => cayleyAt ζ (Γ₁ s) - x with hf₀
  set f₁ : ℝ → ℂ := fun s => cayleyAt ζ (Γ₂ s) - x with hf₁
  set F : ℝ → ℝ → ℂ := fun u s => (1 - u) * f₀ s + u * f₁ s with hF
  have hf₀c : Continuous f₀ := (continuous_cayleyAt_disc hζ Γ₁).sub continuous_const
  have hf₁c : Continuous f₁ := (continuous_cayleyAt_disc hζ Γ₂).sub continuous_const
  have hFc : Continuous fun p : ℝ × ℝ => F p.1 p.2 := by
    simp only [hF]
    exact ((continuous_const.sub (continuous_ofReal.comp continuous_fst)).mul
      (hf₀c.comp continuous_snd)).add ((continuous_ofReal.comp continuous_fst).mul
        (hf₁c.comp continuous_snd))
  have hFim : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s, 0 < (F u s).im := fun u hu s => by
    have h0 : 0 < (f₀ s).im := cayleyAt_sub_im_pos hζ (hd₁ s) x
    have h1 : 0 < (f₁ s).im := cayleyAt_sub_im_pos hζ (hd₂ s) x
    have e : (F u s).im = (1 - u) * (f₀ s).im + u * (f₁ s).im := by
      simp only [hF, add_im, mul_im, sub_re, sub_im, one_re, one_im, ofReal_re, ofReal_im]
      ring
    rw [e]
    rcases eq_or_lt_of_le hu.2 with h' | h'
    · subst h'; simpa using h1
    · nlinarith [hu.1]
  have hFs : ∀ u s, F u (s + 1) = k * F u s := fun u s => by
    simp only [hF, hf₀, hf₁]
    rw [hGΓ₁, hGΓ₂, hkM _ (hd₁ s), hkM _ (hd₂ s)]; ring
  have hstep : ∀ v : ℂ, 0 < v.im → π (cayleyInv ζ x (k * v)) = π (cayleyInv ζ x v) := by
    intro v hv
    have hw := norm_cayleyInv_lt (x := x) hζ hv
    have h := pi_dilDeck hGd hGπ hζ hk hkM 1 hw
    rwa [dilDeck, zpow_one, cayleyAt_cayleyInv hζ hv] at h
  -- the homotopy on `[0,1] × ℝ`
  let Hℝ : C(unitInterval × ℝ, (Aᶜ : Set X)) :=
    ⟨fun p => ⟨π (cayleyInv ζ x (F p.1 (p.2 / (2 * Real.pi)))), hπ.not_mem _
      (norm_cayleyInv_lt hζ (hFim _ p.1.2 _))⟩, by
      refine Continuous.subtype_mk ?_ _
      refine hπ.continuousOn_ball.comp_continuous ?_ fun p =>
        mem_ball_zero_iff.2 (norm_cayleyInv_lt hζ (hFim _ p.1.2 _))
      exact continuousOn_cayleyInv.comp_continuous
        (hFc.comp (by fun_prop : Continuous fun p : unitInterval × ℝ =>
          ((p.1 : ℝ), p.2 / (2 * Real.pi)))) fun p => hFim _ p.1.2 _⟩
  have hint : ∀ (u : unitInterval) (s : ℝ) (m : ℤ),
      π (cayleyInv ζ x (F u (s + m))) = π (cayleyInv ζ x (F u s)) := by
    intro u s m
    have hP : Function.Periodic (fun s => π (cayleyInv ζ x (F u s))) 1 := fun s => by
      show π (cayleyInv ζ x (F u (s + 1))) = π (cayleyInv ζ x (F u s))
      rw [hFs, hstep _ (hFim _ u.2 _)]
    simpa using hP.int_mul m s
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
    apply Subtype.ext
    show π (cayleyInv ζ x (F u (θ / (2 * Real.pi)))) =
      π (cayleyInv ζ x (F u (θ' / (2 * Real.pi))))
    have hθ : θ / (2 * Real.pi) = θ' / (2 * Real.pi) + m := by rw [hm]; field_simp
    rw [hθ, hint]
  let Φ := hq.lift Hℝ hfac
  have hΦ : ∀ u θ, Φ (u, Circle.exp θ) = Hℝ (u, θ) := fun u θ =>
    DFunLike.congr_fun (hq.lift_comp Hℝ hfac) (u, θ)
  have hends : ∀ (u : unitInterval) (γ : C(Circle, (Aᶜ : Set X))) (Γ : C(ℝ, ball (0 : ℂ) 1)),
      (∀ s, π (Γ s) = γ (Circle.exp (2 * Real.pi * s))) →
      (∀ s, F u s = cayleyAt ζ (Γ s) - x) → ∀ e, Φ (u, e) = γ e := by
    intro u γ Γ hΓ hFu e
    obtain ⟨θ, rfl⟩ : ∃ θ, Circle.exp θ = e := ⟨_, Circle.exp_arg e⟩
    rw [hΦ]
    apply Subtype.ext
    show π (cayleyInv ζ x (F u (θ / (2 * Real.pi)))) = _
    rw [hFu, cayleyInv_cayleyAt hζ (mem_ball_zero_iff.1 (Γ _).2), hΓ]
    congr 3; field_simp
  let H : γ₁.Homotopy γ₂ :=
    { toContinuousMap := Φ
      map_zero_left := hends 0 γ₁ Γ₁ hΓ₁ fun s => by simp [hF, hf₀]
      map_one_left := hends 1 γ₂ Γ₂ hΓ₂ fun s => by simp [hF, hf₁] }
  exact ⟨H⟩

end Thurston.MS.IsHoloDiscCover
