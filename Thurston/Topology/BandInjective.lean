module

public import Thurston.Topology.DeckLine
public import Thurston.Topology.StripComponents
public import Thurston.Topology.RingSector

@[expose] public section

/-! # Injectivity of the annular projection on the ring region (band route A, final step)

Setting: two disjoint simple loops `γ_o`, `γ_i` in `X ∖ A`. Their periodic lifts `Γ_o`, `Γ_i`
share the dilation deck element `G` (`M ∘ G = kM` in Cayley coordinates `N = cayleyAt ζ - x`).
Their annulus loops `α_o`, `α_i` are nested Jordan curves around `0` in `dilAnnulus ℓ`, with
`ℓ = |log k|`.

This file first collects the deck-map lemmas:
* `eqOn_dilDeck_of_eq_at`: a deck map agreeing with `dilDeck j` at one point agrees on the disc.
* `dilDeck_line`: `dilDeck j (Γ s) = Γ (s + j)`.
* `false_of_line_image_in_sector`: a fixed-point-free deck map that is no `dilDeck` cannot map a
  lifted line into a closed sector (`dilation_of_line_in_sector`, then
  `false_of_dilation_not_dilDeck`).
* `line_image_disjoint`: a deck map that is no `dilDeck` moves both lifted lines off both lines.
-/

open Set Metric Complex Topology Filter TauCeti

noncomputable section

namespace Thurston.MS.IsHoloDiscCover

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {A : Set X} {π : ℂ → X}

/-- **Agreement with a dilation deck map at one point.** -/
theorem eqOn_dilDeck_of_eq_at (hπ : IsHoloDiscCover A π) {G : ℂ → ℂ}
    (hGd : ∀ z : ℂ, ‖z‖ < 1 → ‖G z‖ < 1) (hGπ : ∀ z : ℂ, ‖z‖ < 1 → π (G z) = π z)
    {ζ : ℂ} {x k : ℝ} (hζ : ‖ζ‖ = 1) (hk : 0 < k)
    (hkM : ∀ z : ℂ, ‖z‖ < 1 → cayleyAt ζ (G z) - x = k * (cayleyAt ζ z - x))
    {h : ℂ → ℂ} (hh : IsDiskAutPlus h) (hhπ : ∀ z : ℂ, ‖z‖ < 1 → π (h z) = π z) {j : ℤ}
    {z₀ : ℂ} (hz₀ : ‖z₀‖ < 1) (heq : h z₀ = dilDeck ζ x k j z₀) :
    EqOn h (dilDeck ζ x k j) (ball 0 1) :=
  hπ.eqOn_of_lift isOpen_ball (convex_ball 0 1)
    (fun z hz => (IsDiskAutPlus.continuousAt hh (mem_ball_zero_iff.1 hz).le).continuousWithinAt)
    (continuousOn_dilDeck hζ hk j)
    (fun z hz => isDiskAutPlus_mapsTo_disk h hh z (mem_ball_zero_iff.1 hz))
    (fun z hz => norm_dilDeck_lt hζ hk j (mem_ball_zero_iff.1 hz))
    (fun z hz => by
      rw [hhπ z (mem_ball_zero_iff.1 hz), pi_dilDeck hGd hGπ hζ hk hkM j (mem_ball_zero_iff.1 hz)])
    (mem_ball_zero_iff.2 hz₀) heq

/-- `dilDeck j` moves the lifted line along itself. -/
theorem dilDeck_line {Γ : C(ℝ, ball (0 : ℂ) 1)} {G : ℂ → ℂ}
    (hGΓ : ∀ s, (Γ (s + 1) : ℂ) = G (Γ s)) {ζ : ℂ} {x k : ℝ} (hζ : ‖ζ‖ = 1) (hk : 0 < k)
    (hkM : ∀ z : ℂ, ‖z‖ < 1 → cayleyAt ζ (G z) - x = k * (cayleyAt ζ z - x)) (s : ℝ) (j : ℤ) :
    dilDeck ζ x k j (Γ s) = Γ (s + j) := by
  rw [dilDeck, ← cayleyAt_shift_int hGΓ hk hkM s j,
    cayleyInv_cayleyAt hζ (mem_ball_zero_iff.1 (Γ _).2)]

/-- **A deck map that is no dilation deck map cannot send a lifted line into a sector.** -/
theorem false_of_line_image_in_sector (hπ : IsHoloDiscCover A π) (γ : C(Circle, (Aᶜ : Set X)))
    (hs : IsSimpleLoop γ) {Γ : C(ℝ, ball (0 : ℂ) 1)}
    (hΓ : ∀ s, π (Γ s) = γ (Circle.exp (2 * Real.pi * s))) {G : ℂ → ℂ}
    (hGd : ∀ z : ℂ, ‖z‖ < 1 → ‖G z‖ < 1) (hGπ : ∀ z : ℂ, ‖z‖ < 1 → π (G z) = π z)
    (hGΓ : ∀ s, (Γ (s + 1) : ℂ) = G (Γ s)) {ζ : ℂ} {x k : ℝ} (hζ : ‖ζ‖ = 1) (hk : 0 < k)
    (hk1 : k ≠ 1) (hkM : ∀ z : ℂ, ‖z‖ < 1 → cayleyAt ζ (G z) - x = k * (cayleyAt ζ z - x))
    {d : ℂ → ℂ} (hd : IsDiskAutPlus d) (hdπ : ∀ z : ℂ, ‖z‖ < 1 → π (d z) = π z)
    (hnot : ∀ j : ℤ, ¬ EqOn d (dilDeck ζ x k j) (ball 0 1)) {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁)
    (hθ₂ : θ₂ < Real.pi) (hsec : ∀ s, arg (cayleyAt ζ (d (Γ s)) - x) ∈ Icc θ₁ θ₂) : False := by
  have hfree : ∀ z : ℂ, ‖z‖ < 1 → d z ≠ z := fun z hz hdz =>
    hnot 0 (eqOn_dilDeck_of_eq_at hπ hGd hGπ hζ hk hkM hd hdπ hz
      (by rw [hdz, dilDeck_zero hζ hz]))
  obtain ⟨c, hc, hdc⟩ := dilation_of_line_in_sector hGΓ hζ hk hk1 hkM hd hfree hθ₁ hθ₂ hsec
  exact false_of_dilation_not_dilDeck hπ γ hs hΓ hGd hGπ hGΓ hζ hk hk1 hkM hd hdπ hc hdc hnot

/-- **A deck map that is no dilation deck map moves the lifted lines off both lines.** -/
theorem line_image_disjoint (hπ : IsHoloDiscCover A π) (γa γb : C(Circle, (Aᶜ : Set X)))
    (hsa : IsSimpleLoop γa) (hab : ∀ θ θ', (γa θ : X) ≠ γb θ')
    {Γa Γb : C(ℝ, ball (0 : ℂ) 1)}
    (hΓa : ∀ s, π (Γa s) = γa (Circle.exp (2 * Real.pi * s)))
    (hΓb : ∀ s, π (Γb s) = γb (Circle.exp (2 * Real.pi * s))) {G : ℂ → ℂ}
    (hGd : ∀ z : ℂ, ‖z‖ < 1 → ‖G z‖ < 1) (hGπ : ∀ z : ℂ, ‖z‖ < 1 → π (G z) = π z)
    (hGΓa : ∀ s, (Γa (s + 1) : ℂ) = G (Γa s)) {ζ : ℂ} {x k : ℝ} (hζ : ‖ζ‖ = 1) (hk : 0 < k)
    (hkM : ∀ z : ℂ, ‖z‖ < 1 → cayleyAt ζ (G z) - x = k * (cayleyAt ζ z - x))
    {d : ℂ → ℂ} (hd : IsDiskAutPlus d) (hdπ : ∀ z : ℂ, ‖z‖ < 1 → π (d z) = π z)
    (hnot : ∀ j : ℤ, ¬ EqOn d (dilDeck ζ x k j) (ball 0 1)) (s s' : ℝ) :
    d (Γa s) ≠ Γa s' ∧ d (Γa s) ≠ Γb s' := by
  have hda : ‖(Γa s : ℂ)‖ < 1 := mem_ball_zero_iff.1 (Γa s).2
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨j, hj⟩ := eqOn_dilDeck_of_mem_line hπ γa hsa hΓa hGd hGπ hGΓa hζ hk hkM hd hdπ h
    exact hnot j hj
  · apply hab (Circle.exp (2 * Real.pi * s)) (Circle.exp (2 * Real.pi * s'))
    rw [← hΓa, ← hΓb, ← h, hdπ _ hda]

/-- **Injectivity of the annular projection on the closed ring region (band route A).** Let `v`,
`v'` be points of `ℍ` whose `hqMap`-images lie in the closed ring region between the outer loop
`α_o` and the inner loop `α_i`. If `π(N⁻¹ v) = π(N⁻¹ v')`, then `hqMap v = hqMap v'`. -/
theorem hqMap_eq_of_pi_eq (hπ : IsHoloDiscCover A π) (γo γi : C(Circle, (Aᶜ : Set X)))
    (hso : IsSimpleLoop γo) (hsi : IsSimpleLoop γi) (hoi : ∀ θ θ', (γo θ : X) ≠ γi θ')
    {Γo Γi : C(ℝ, ball (0 : ℂ) 1)}
    (hΓo : ∀ s, π (Γo s) = γo (Circle.exp (2 * Real.pi * s)))
    (hΓi : ∀ s, π (Γi s) = γi (Circle.exp (2 * Real.pi * s))) {G : ℂ → ℂ}
    (hGd : ∀ z : ℂ, ‖z‖ < 1 → ‖G z‖ < 1) (hGπ : ∀ z : ℂ, ‖z‖ < 1 → π (G z) = π z)
    (hGΓo : ∀ s, (Γo (s + 1) : ℂ) = G (Γo s)) (hGΓi : ∀ s, (Γi (s + 1) : ℂ) = G (Γi s))
    {ζ : ℂ} {x k : ℝ} (hζ : ‖ζ‖ = 1) (hk : 0 < k) (hk1 : k ≠ 1)
    (hkM : ∀ z : ℂ, ‖z‖ < 1 → cayleyAt ζ (G z) - x = k * (cayleyAt ζ z - x))
    (αo αi : C(Circle, ℂ))
    (hαo : ∀ s : ℝ, αo (Circle.exp (2 * Real.pi * s)) =
      hqMap |Real.log k| (cayleyAt ζ (Γo s) - x))
    (hαi : ∀ s : ℝ, αi (Circle.exp (2 * Real.pi * s)) =
      hqMap |Real.log k| (cayleyAt ζ (Γi s) - x))
    (hJo : IsJordanCurve (range αo)) (hJi : IsJordanCurve (range αi))
    (hmo : ∀ θ, αo θ ∈ dilAnnulus |Real.log k|) (hmi : ∀ θ, αi θ ∈ dilAnnulus |Real.log k|)
    {v v' : ℂ} (hv : 0 < v.im) (hv' : 0 < v'.im)
    (hΩ : hqMap |Real.log k| v ∈ filledHull (range αo) \ (filledHull (range αi) \ range αi))
    (hΩ' : hqMap |Real.log k| v' ∈ filledHull (range αo) \ (filledHull (range αi) \ range αi))
    (hπeq : π (cayleyInv ζ x v) = π (cayleyInv ζ x v')) :
    hqMap |Real.log k| v = hqMap |Real.log k| v' := by
  set ℓ := |Real.log k| with hℓ
  have hℓpos : 0 < ℓ := abs_pos.2 (Real.log_ne_zero_of_pos_of_ne_one hk hk1)
  have hdo : ∀ s, ‖(Γo s : ℂ)‖ < 1 := fun s => mem_ball_zero_iff.1 (Γo s).2
  have hdi : ∀ s, ‖(Γi s : ℂ)‖ < 1 := fun s => mem_ball_zero_iff.1 (Γi s).2
  have hwv := norm_cayleyInv_lt (x := x) hζ hv
  have hwv' := norm_cayleyInv_lt (x := x) hζ hv'
  obtain ⟨h, hh, hhw, hhπ⟩ := hπ.exists_deck hwv hwv' hπeq
  by_cases hdil : ∃ j : ℤ, EqOn h (dilDeck ζ x k j) (ball 0 1)
  · obtain ⟨j, hj⟩ := hdil
    rw [← cayleyAt_cayleyInv (x := x) hζ hv', ← hhw, hj (mem_ball_zero_iff.2 hwv),
      hqMap_dilDeck hζ hk hk1 j hv]
  exfalso
  push Not at hdil
  -- the inverse deck map
  obtain ⟨g, hg, hgh, hhg⟩ := isDiskAutPlus_inv h hh
  have hgD := isDiskAutPlus_mapsTo_disk g hg
  have hhD := isDiskAutPlus_mapsTo_disk h hh
  have hgπ : ∀ z : ℂ, ‖z‖ < 1 → π (g z) = π z := fun z hz => by
    rw [← hhπ _ (hgD z hz), hhg z hz.le]
  have hgnot : ∀ j : ℤ, ¬ EqOn g (dilDeck ζ x k j) (ball 0 1) := by
    intro j hj
    have h1 : g (Γo 0) = Γo (0 + j) := by
      rw [hj (mem_ball_zero_iff.2 (hdo 0)), dilDeck_line hGΓo hζ hk hkM]
    have h2 : h (Γo (0 + j)) = Γo 0 := by rw [← h1, hhg _ (hdo 0).le]
    obtain ⟨m, hm⟩ := eqOn_dilDeck_of_mem_line hπ γo hso hΓo hGd hGπ hGΓo hζ hk hkM hh hhπ h2
    exact hdil m hm
  -- the closed ring region, and its `hqMap`-preimage `S`
  set Ωc := filledHull (range αo) \ (filledHull (range αi) \ range αi) with hΩc
  set S : Set ℂ := {w | 0 < w.im ∧ hqMap ℓ w ∈ Ωc} with hS
  set U : Set ℂ := {w | 0 < w.im} with hU
  set Lo : Set ℂ := range fun s => cayleyAt ζ (Γo s) - x with hLo
  set Li : Set ℂ := range fun s => cayleyAt ζ (Γi s) - x with hLi
  have hcover : ∀ θ : Circle, ∃ s : ℝ, Circle.exp (2 * Real.pi * s) = θ := fun θ =>
    ⟨Complex.arg θ / (2 * Real.pi), by
      rw [mul_div_cancel₀ _ (by positivity)]; exact Circle.exp_arg θ⟩
  -- points of `ℍ` over the loops lie on the lifted lines
  have honline : ∀ w, 0 < w.im → hqMap ℓ w ∈ range αo → w ∈ Lo := by
    rintro w hw ⟨θ, hθ⟩
    obtain ⟨s, rfl⟩ := hcover θ
    rw [hαo] at hθ
    obtain ⟨j, hj⟩ := exists_eq_of_hqMap_eq_lift hGΓo hζ hk hk1 hkM hw hθ.symm
    exact ⟨_, hj.symm⟩
  have hinline : ∀ w, 0 < w.im → hqMap ℓ w ∈ range αi → w ∈ Li := by
    rintro w hw ⟨θ, hθ⟩
    obtain ⟨s, rfl⟩ := hcover θ
    rw [hαi] at hθ
    obtain ⟨j, hj⟩ := exists_eq_of_hqMap_eq_lift hGΓi hζ hk hk1 hkM hw hθ.symm
    exact ⟨_, hj.symm⟩
  -- the sector containing `S`
  obtain ⟨po, hpo, hmaxo⟩ := (isCompact_range αo.continuous).exists_isMaxOn
    (range_nonempty _) continuous_norm.continuousOn
  obtain ⟨pi, hpi, hmini⟩ := (isCompact_range αi.continuous).exists_isMinOn
    (range_nonempty _) continuous_norm.continuousOn
  have hpoA : po ∈ dilAnnulus ℓ := by obtain ⟨θ, rfl⟩ := hpo; exact hmo θ
  have hpiA : pi ∈ dilAnnulus ℓ := by obtain ⟨θ, rfl⟩ := hpi; exact hmi θ
  have h0i : (0 : ℂ) ∈ filledHull (range αi) :=
    zero_mem_filledHull_annulus_loop Γi hGΓi hζ hk hk1 hkM αi hαi
  have hm0 : 0 < ‖pi‖ := (Real.exp_pos _).trans hpiA.1
  have hsec : ∀ w ∈ S, arg w ∈ Icc (-(ℓ * Real.log ‖po‖ / (2 * Real.pi)))
      (-(ℓ * Real.log ‖pi‖ / (2 * Real.pi))) := fun w hw => by
    have hb := ringRegion_subset_closedAnnulus hJo hJi h0i hm0 (fun z hz => hmini hz)
      (fun z hz => hmaxo hz) hw.2.1 hw.2.2
    exact (arg_mem_Icc_of_norm_hqMap hℓpos hpiA.1 hpoA.2 hb).2.2
  have hbounds := arg_mem_Icc_of_norm_hqMap hℓpos hpiA.1 hpoA.2
    (ringRegion_subset_closedAnnulus hJo hJi h0i hm0 (fun z hz => hmini hz) (fun z hz => hmaxo hz)
      hΩ.1 hΩ.2)
  set θ₁ := -(ℓ * Real.log ‖po‖ / (2 * Real.pi))
  set θ₂ := -(ℓ * Real.log ‖pi‖ / (2 * Real.pi))
  obtain ⟨hθ₁, hθ₂, -⟩ := hbounds
  have hθle : θ₁ ≤ θ₂ := by
    have := (arg_mem_Icc_of_norm_hqMap hℓpos hpiA.1 hpoA.2
      (ringRegion_subset_closedAnnulus hJo hJi h0i hm0 (fun z hz => hmini hz)
        (fun z hz => hmaxo hz) hΩ.1 hΩ.2)).2.2
    exact this.1.trans this.2
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_im
  -- conjugated deck maps
  have hcont : ∀ {d : ℂ → ℂ}, IsDiskAutPlus d →
      ContinuousOn (fun w => cayleyAt ζ (d (cayleyInv ζ x w)) - x) U := by
    intro d hd w hw
    have hz := norm_cayleyInv_lt (x := x) hζ hw
    have hdz := isDiskAutPlus_mapsTo_disk d hd _ hz
    have c1 : ContinuousAt (cayleyInv ζ x) w :=
      continuousOn_cayleyInv.continuousAt (hUo.mem_nhds hw)
    have c2 : ContinuousAt d (cayleyInv ζ x w) := IsDiskAutPlus.continuousAt hd hz.le
    have c3 : ContinuousAt (cayleyAt ζ) (d (cayleyInv ζ x w)) :=
      (cayleyAt_differentiableAt (sub_ne_zero_of_norm hζ hdz)).continuousAt
    exact (ContinuousAt.comp (g := cayleyAt ζ) (f := fun w => d (cayleyInv ζ x w)) c3
      (ContinuousAt.comp (g := d) (f := cayleyInv ζ x) c2 c1)).sub continuousAt_const
      |>.continuousWithinAt
  have hmaps : ∀ {d : ℂ → ℂ}, IsDiskAutPlus d →
      MapsTo (fun w => cayleyAt ζ (d (cayleyInv ζ x w)) - x) U U := fun hd w hw =>
    cayleyAt_sub_im_pos hζ (isDiskAutPlus_mapsTo_disk _ hd _ (norm_cayleyInv_lt hζ hw)) x
  have hio : ∀ θ θ', (γi θ : X) ≠ γo θ' := fun θ θ' h => hoi θ' θ h.symm
  have hdisjB : ∀ {d : ℂ → ℂ}, IsDiskAutPlus d → (∀ z : ℂ, ‖z‖ < 1 → π (d z) = π z) →
      (∀ j : ℤ, ¬ EqOn d (dilDeck ζ x k j) (ball 0 1)) →
      Disjoint ((fun w => cayleyAt ζ (d (cayleyInv ζ x w)) - x) '' (Lo ∪ Li)) (Lo ∪ Li) := by
    intro d hd hdπ hdn
    have hdD := isDiskAutPlus_mapsTo_disk d hd
    rw [disjoint_left]
    rintro _ ⟨w, hwB, rfl⟩ hB
    rcases hwB with ⟨s, rfl⟩ | ⟨s, rfl⟩ <;> rcases hB with ⟨s', hs'⟩ | ⟨s', hs'⟩ <;>
      dsimp only at hs'
    · rw [cayleyInv_cayleyAt hζ (hdo s), sub_left_inj] at hs'
      exact (line_image_disjoint hπ γo γi hso hoi hΓo hΓi hGd hGπ hGΓo hζ hk hkM hd hdπ hdn s
        s').1 (cayleyAt_injOn hζ (mem_ball_zero_iff.2 (hdD _ (hdo s)))
          (mem_ball_zero_iff.2 (hdo s')) hs'.symm)
    · rw [cayleyInv_cayleyAt hζ (hdo s), sub_left_inj] at hs'
      exact (line_image_disjoint hπ γo γi hso hoi hΓo hΓi hGd hGπ hGΓo hζ hk hkM hd hdπ hdn s
        s').2 (cayleyAt_injOn hζ (mem_ball_zero_iff.2 (hdD _ (hdo s)))
          (mem_ball_zero_iff.2 (hdi s')) hs'.symm)
    · rw [cayleyInv_cayleyAt hζ (hdi s), sub_left_inj] at hs'
      exact (line_image_disjoint hπ γi γo hsi hio hΓi hΓo hGd hGπ hGΓi hζ hk hkM hd hdπ hdn s
        s').2 (cayleyAt_injOn hζ (mem_ball_zero_iff.2 (hdD _ (hdi s)))
          (mem_ball_zero_iff.2 (hdo s')) hs'.symm)
    · rw [cayleyInv_cayleyAt hζ (hdi s), sub_left_inj] at hs'
      exact (line_image_disjoint hπ γi γo hsi hio hΓi hΓo hGd hGπ hGΓi hζ hk hkM hd hdπ hdn s
        s').1 (cayleyAt_injOn hζ (mem_ball_zero_iff.2 (hdD _ (hdi s)))
          (mem_ball_zero_iff.2 (hdi s')) hs'.symm)
  -- the region `S`
  have hΩcl : IsClosed Ωc :=
    (isCompact_filledHull_of_isJordanCurve hJo).isClosed.sdiff
      (by rw [← hJi.interior_filledHull]; exact isOpen_interior)
  have hrel : ∀ w ∈ U, w ∈ closure S → w ∈ S := fun w hw hwc => by
    refine ⟨hw, ?_⟩
    have := (continuousAt_hqMap (ℓ := ℓ) hw).continuousWithinAt.mem_closure_image hwc
    exact closure_minimal (by rintro _ ⟨y, hy, rfl⟩; exact hy.2) hΩcl this
  have hint : ∀ w ∈ S, w ∉ Lo ∪ Li → S ∈ 𝓝 w := fun w hw hwB => by
    have hno : hqMap ℓ w ∉ range αo := fun h => hwB (Or.inl (honline w hw.1 h))
    have hni : hqMap ℓ w ∉ range αi := fun h => hwB (Or.inr (hinline w hw.1 h))
    have hR : hqMap ℓ w ∈ ringRegion (range αo) (range αi) :=
      ⟨⟨hw.2.1, hno⟩, fun h => hw.2.2 ⟨h, hni⟩⟩
    have hRsub : ringRegion (range αo) (range αi) ⊆ Ωc := fun y hy => ⟨hy.1.1, fun h => hy.2 h.1⟩
    filter_upwards [hUo.mem_nhds hw.1, (continuousAt_hqMap hw.1).preimage_mem_nhds
      ((isOpen_ringRegion hJo hJi).mem_nhds hR)] with y hy1 hy2
    exact ⟨hy1, hRsub hy2⟩
  have hne : ∃ w ∈ U, w ∉ S := by
    have hpos : 0 < θ₁ / 2 := by linarith
    have hlt : θ₁ / 2 < Real.pi := by linarith
    refine ⟨Complex.cos (θ₁ / 2 : ℝ) + Complex.sin (θ₁ / 2 : ℝ) * I, ?_, fun hw => ?_⟩
    · show 0 < (Complex.cos (θ₁ / 2 : ℝ) + Complex.sin (θ₁ / 2 : ℝ) * I).im
      simp only [add_im, mul_im, I_re, I_im, mul_zero, mul_one, zero_add, ← ofReal_cos,
        ← ofReal_sin, ofReal_im, ofReal_re]
      simpa using Real.sin_pos_of_pos_of_lt_pi hpos hlt
    · have := (hsec _ hw).1
      rw [arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], hlt.le⟩] at this
      linarith
  have hconnLine : ∀ Γ : C(ℝ, ball (0 : ℂ) 1),
      IsPreconnected (range fun s => cayleyAt ζ (Γ s) - x) := fun Γ =>
    isPreconnected_range ((continuous_cayleyAt_disc hζ Γ).sub continuous_const)
  have hBU : Lo ∪ Li ⊆ U := by
    rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩)
    · exact cayleyAt_sub_im_pos hζ (hdo s) x
    · exact cayleyAt_sub_im_pos hζ (hdi s) x
  -- inverse relations
  have hHH' : ∀ w ∈ U, (fun w => cayleyAt ζ (h (cayleyInv ζ x w)) - x)
      ((fun w => cayleyAt ζ (g (cayleyInv ζ x w)) - x) w) = w := fun w hw => by
    have hz := norm_cayleyInv_lt (x := x) hζ hw
    dsimp only
    rw [cayleyInv_cayleyAt hζ (hgD _ hz), hhg _ hz.le, cayleyAt_cayleyInv hζ hw]
  have hH'H : ∀ w ∈ U, (fun w => cayleyAt ζ (g (cayleyInv ζ x w)) - x)
      ((fun w => cayleyAt ζ (h (cayleyInv ζ x w)) - x) w) = w := fun w hw => by
    have hz := norm_cayleyInv_lt (x := x) hζ hw
    dsimp only
    rw [cayleyInv_cayleyAt hζ (hhD _ hz), hgh _ hz.le, cayleyAt_cayleyInv hζ hw]
  have hvS : v ∈ S := ⟨hv, hΩ⟩
  have hHv : (fun w => cayleyAt ζ (h (cayleyInv ζ x w)) - x) v ∈ S := by
    dsimp only
    rw [hhw, cayleyAt_cayleyInv hζ hv']
    exact ⟨hv', hΩ'⟩
  have hcase := exists_line_image_subset hUo (convex_halfSpace_im_gt 0).isPreconnected
    (fun w (hw : w ∈ S) => hw.1) hrel hint hne (hconnLine Γo) (hconnLine Γi) hBU (hmaps hh) (hmaps hg)
    (hcont hh) (hcont hg) hHH' hH'H (hdisjB hh hhπ hdil) (hdisjB hg hgπ hgnot) hvS hHv
  -- every case maps a whole lifted line into the sector
  have hclose : ∀ {d : ℂ → ℂ}, IsDiskAutPlus d → (∀ z : ℂ, ‖z‖ < 1 → π (d z) = π z) →
      (∀ j : ℤ, ¬ EqOn d (dilDeck ζ x k j) (ball 0 1)) →
      ∀ (γc : C(Circle, (Aᶜ : Set X))) (Γc : C(ℝ, ball (0 : ℂ) 1)), IsSimpleLoop γc →
      (∀ s, π (Γc s) = γc (Circle.exp (2 * Real.pi * s))) →
      (∀ s, (Γc (s + 1) : ℂ) = G (Γc s)) →
      (fun w => cayleyAt ζ (d (cayleyInv ζ x w)) - x) '' (range fun s => cayleyAt ζ (Γc s) - x)
        ⊆ S → False := by
    intro d hd hdπ hdn γc Γc hsc hΓc hGΓc hsub
    refine false_of_line_image_in_sector hπ γc hsc hΓc hGd hGπ hGΓc hζ hk hk1 hkM hd hdπ hdn
      hθ₁ hθ₂ fun s => ?_
    have hmem := hsub ⟨_, ⟨s, rfl⟩, rfl⟩
    have := hsec _ hmem
    dsimp only at this
    rwa [cayleyInv_cayleyAt hζ (mem_ball_zero_iff.1 (Γc s).2)] at this
  rcases hcase with (h1 | h1) | (h1 | h1)
  · exact hclose hh hhπ hdil γo Γo hso hΓo hGΓo h1
  · exact hclose hh hhπ hdil γi Γi hsi hΓi hGΓi h1
  · exact hclose hg hgπ hgnot γo Γo hso hΓo hGΓo h1
  · exact hclose hg hgπ hgnot γi Γi hsi hΓi hGΓi h1

end Thurston.MS.IsHoloDiscCover
