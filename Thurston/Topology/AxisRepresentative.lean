module

public import Thurston.Topology.DilationLift
public import Thurston.Topology.SameDeck

@[expose] public section

/-! # Closed representatives obtained by projecting the hyperbolic axis -/

open Set Metric Complex Topology Function unitInterval

noncomputable section
namespace Thurston.MS.IsHoloDiscCover

private theorem exists_circleMap_of_period_one {Y : Type*} [TopologicalSpace Y]
    (f : C(ℝ, Y)) (hf : Periodic f 1) :
    ∃ g : C(Circle, Y), ∀ s : ℝ, g (Circle.exp (2 * Real.pi * s)) = f s := by
  have hq : IsQuotientMap Circle.exp := Circle.isCoveringMap_exp.isQuotientMap
    (fun c => ⟨_, Circle.exp_arg c⟩)
  let F : C(ℝ, Y) := f.comp ⟨fun θ => θ / (2 * Real.pi), continuous_id.div_const _⟩
  have hF : FactorsThrough F Circle.exp := by
    intro a b hab
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hab
    have he : a / (2 * Real.pi) = b / (2 * Real.pi) + m := by
      rw [hm]
      field_simp
    change f (a / (2 * Real.pi)) = f (b / (2 * Real.pi))
    rw [he]
    simpa using hf.int_mul m (b / (2 * Real.pi))
  let g := hq.lift F hF
  refine ⟨g, fun s => ?_⟩
  have h := DFunLike.congr_fun (hq.lift_comp F hF) (2 * Real.pi * s)
  change g (Circle.exp (2 * Real.pi * s)) = f ((2 * Real.pi * s) / (2 * Real.pi)) at h
  simpa only [mul_div_cancel_left₀ _ (by positivity : (2 * Real.pi) ≠ 0)] using h

/-- The periodic deck action admits an injective parametrisation of
its whole axis. Its projection is freely homotopic to the original loop. -/
theorem exists_axis_representative_of_dilationLift
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {A : Set X} {p : ℂ → X} (hp : IsHoloDiscCover A p)
    (γ : C(Circle, (Aᶜ : Set X))) (L : DilationLift p γ) :
    ∃ δ : C(Circle, (Aᶜ : Set X)), γ.Homotopic δ ∧ ∃ K : DilationLift p δ,
      K.upper = L.upper ∧ K.centre = L.centre ∧ K.deck = L.deck ∧ K.multiplier = L.multiplier ∧
      Injective K.lift ∧ range (fun s => (K.lift s : ℂ)) =
        {z | ‖z‖ < 1 ∧ (cayleyAt L.upper z).re = L.centre} := by
  rcases L with ⟨Λ, hΛ, G, hG, hGπ, hGΛ, ζ, hζ, x, k, hk, hk₁, hGnorm⟩
  let W (s : ℝ) : ℂ := (Real.exp (Real.log k * s) : ℂ) * Complex.I
  have hWc : Continuous W := by dsimp [W]; fun_prop
  have hWre (s : ℝ) : (W s).re = 0 := by
    simp only [W, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, zero_mul, sub_zero]
  have hWim (s : ℝ) : (W s).im = Real.exp (Real.log k * s) := by
    simp only [W, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, add_zero]
  have hWpos (s : ℝ) : 0 < (W s).im := by rw [hWim]; exact Real.exp_pos _
  have hWstep (s : ℝ) : W (s + 1) = (k : ℂ) * W s := by
    change (↑(Real.exp (Real.log k * (s + 1))) : ℂ) * Complex.I =
      (k : ℂ) * ((Real.exp (Real.log k * s) : ℂ) * Complex.I)
    rw [mul_add, mul_one, Real.exp_add, Real.exp_log hk, Complex.ofReal_mul]
    ring
  let Γ : C(ℝ, ball (0 : ℂ) 1) := ⟨fun s =>
      ⟨cayleyInv ζ x (W s), mem_ball_zero_iff.2 (norm_cayleyInv_lt hζ (hWpos s))⟩,
    (continuousOn_cayleyInv.comp_continuous hWc hWpos).subtype_mk _⟩
  have hGc (z : ℂ) (hz : ‖z‖ < 1) : ‖G z‖ < 1 := isDiskAutPlus_mapsTo_disk G hG z hz
  have hΓnorm (s : ℝ) : ‖(Γ s : ℂ)‖ < 1 := mem_ball_zero_iff.1 (Γ s).2
  have hΓchart (s : ℝ) : cayleyAt ζ (Γ s) - x = W s := cayleyAt_cayleyInv hζ (hWpos s)
  have hGΓ (s : ℝ) : (Γ (s + 1) : ℂ) = G (Γ s) := by
    rw [← cayleyInv_cayleyAt (x := x) hζ (hGc _ (hΓnorm s)), hGnorm _ (hΓnorm s),
      hΓchart, ← hWstep]
    rfl
  let F : C(ℝ, ((Aᶜ : Set X))) :=
    ⟨fun s => ⟨p (Γ s), hp.not_mem _ (hΓnorm s)⟩,
      (hp.continuousOn_ball.comp_continuous
        (continuous_subtype_val.comp Γ.continuous) (fun s => (Γ s).2)).subtype_mk _⟩
  have hF : Periodic F 1 := fun s => Subtype.ext (by
    change p (Γ (s + 1)) = p (Γ s)
    rw [hGΓ, hGπ _ (hΓnorm s)])
  obtain ⟨δ, hδ⟩ := exists_circleMap_of_period_one F hF
  have hΓδ (s : ℝ) : p (Γ s) = δ (Circle.exp (2 * Real.pi * s)) :=
    congrArg Subtype.val (hδ s).symm
  have hklog : Real.log k ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hk hk₁
  have hinj : Injective Γ := by
    intro s t h
    have he := (hΓchart s).symm.trans ((congrArg (fun z : ball (0 : ℂ) 1 =>
      cayleyAt ζ z - (x : ℂ)) h).trans (hΓchart t))
    have hi := congrArg Complex.im he
    rw [hWim, hWim] at hi
    exact mul_left_cancel₀ hklog (Real.exp_injective hi)
  let K : DilationLift p δ := ⟨Γ, hΓδ, G, hG, hGπ, hGΓ, ζ, hζ, x, k, hk, hk₁, hGnorm⟩
  refine ⟨δ, homotopic_of_same_deck hp γ δ hΛ hΓδ hGc hGπ hGΛ hGΓ hζ hk hGnorm,
    K, rfl, rfl, rfl, rfl, hinj, ?_⟩
  change range (fun s => (Γ s : ℂ)) = {z | ‖z‖ < 1 ∧ (cayleyAt ζ z).re = x}
  ext z
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨hΓnorm s, ?_⟩
    have hh : (cayleyAt ζ (Γ s)).re - x = 0 := by
      simpa only [sub_re, ofReal_re, hWre] using congrArg Complex.re (hΓchart s)
    exact sub_eq_zero.1 hh
  · rintro ⟨hz, hre⟩
    let v := cayleyAt ζ z - (x : ℂ)
    have hvim : 0 < v.im := cayleyAt_sub_im_pos hζ hz x
    have hvre : v.re = 0 := by simp [v, sub_re, hre]
    let s := Real.log v.im / Real.log k
    have hs : Real.log k * s = Real.log v.im := by
      dsimp [s]
      field_simp
    have hWs : W s = v := by
      apply Complex.ext
      · rw [hWre, hvre]
      · rw [hWim, hs, Real.exp_log hvim]
    refine ⟨s, ?_⟩
    change cayleyInv ζ x (W s) = z
    rw [hWs]
    exact cayleyInv_cayleyAt hζ hz

/-- An essential nonperipheral loop has a freely homotopic representative
whose lift is the whole hyperbolic axis of its periodic deck map. -/
theorem exists_axis_representative
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X] [CompactSpace X]
    {A : Set X} (hA : A.Finite) {p : ℂ → X} (hp : IsHoloDiscCover A p)
    (γ : C(Circle, (Aᶜ : Set X))) (hess : IsEssentialLoop γ)
    (hnp : ¬ ∃ a ∈ A, ∀ U ∈ 𝓝 a, ∃ γ' : C(Circle, (Aᶜ : Set X)),
      γ'.Homotopic γ ∧ ∀ θ, (γ' θ : X) ∈ U)
    (w₀ : ball (0 : ℂ) 1) (hw₀ : p w₀ = γ 1) :
    ∃ δ : C(Circle, (Aᶜ : Set X)), γ.Homotopic δ ∧
      ∃ Γ : C(ℝ, ball (0 : ℂ) 1),
        (∀ s, p (Γ s) = δ (Circle.exp (2 * Real.pi * s))) ∧
        ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∃ x : ℝ,
          range (fun s => (Γ s : ℂ)) = {z | ‖z‖ < 1 ∧ (cayleyAt ζ z).re = x} ∧
          ∀ β : C(Circle, (Aᶜ : Set X)), γ.Homotopic β →
            ∃ Δ : C(ℝ, ball (0 : ℂ) 1),
              (∀ s, p (Δ s) = β (Circle.exp (2 * Real.pi * s))) ∧
              ∃ q : Path (cayleyLow ζ x) ζ,
                ∀ t : I, t ≠ 0 → t ≠ 1 → ∃ s : ℝ, q t = (Δ s : ℂ) := by
  obtain ⟨L⟩ := hp.nonempty_dilationLift hA γ hess hnp w₀ hw₀
  obtain ⟨δ, hδ, K, -, -, -, -, -, hK⟩ := hp.exists_axis_representative_of_dilationLift γ L
  exact ⟨δ, hδ, K.lift, K.projects, L.upper, L.upper_norm, L.centre, hK, L.exists_lift_with_ends hp⟩

end Thurston.MS.IsHoloDiscCover

