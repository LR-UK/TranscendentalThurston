module

public import Thurston.Topology.SimpleAxisRepresentative
public import Thurston.Topology.AnnulusNearCore
public import Thurston.Topology.InjectiveNearCompact
public import Thurston.Topology.CoreLift
public import Thurston.Topology.ModFinite
public import Thurston.Topology.SerialBridge

@[expose] public section

/-! # A conformal annulus for an essential simple curve -/

open Set Filter Metric Topology Complex LiZhongQC TauCeti Thurston.MS.IsHoloDiscCover
open scoped Manifold ENNReal

noncomputable section
namespace Thurston.DilationLift

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X]
  {A : Finset X} {p : ℂ → X} {γ : C(Circle, puncturedOpens A)}

private theorem locally_injective_annProj
    (L : DilationLift p γ) (hp : MS.IsHoloDiscCover (A : Set X) p)
    {w₀ : ℂ} (hw₀ : w₀ ∈ dilAnnulus |Real.log L.multiplier|) :
    ∃ U ∈ 𝓝 w₀, InjOn (MS.IsHoloDiscCover.annProj p L.upper L.centre |Real.log L.multiplier|) U := by
  let ℓ := |Real.log L.multiplier|
  have hℓ : 0 < ℓ := abs_pos.2 (Real.log_ne_zero_of_pos_of_ne_one L.multiplier_pos L.multiplier_ne_one)
  let θ := arg w₀
  let v (w : ℂ) := branch ℓ θ w
  let F (w : ℂ) := cayleyInv L.upper L.centre (v w)
  have hD : IsOpen (dilAnnulus ℓ) := isOpen_annulus _ _
  have hv (w : ℂ) (hw : w ∈ dilAnnulus ℓ) : 0 < (v w).im := branch_mem hℓ θ hw
  have hwpos : 0 < ‖w₀‖ := (Real.exp_pos _).trans hw₀.1
  have hslit : w₀ * exp (-(θ * I)) ∈ slitPlane := by
    have he : w₀ * exp (-(θ * I)) = (‖w₀‖ : ℂ) := by
      conv_lhs => rw [← norm_mul_exp_arg_mul_I w₀]
      rw [mul_assoc, ← exp_add, show (arg w₀ : ℂ) * I + -(θ * I) = 0 by
        dsimp [θ]; ring, exp_zero, mul_one]
    rw [he, ofReal_mem_slitPlane]
    exact hwpos
  have hvc : ContinuousAt v w₀ := (branch_differentiableAt θ hslit).continuousAt
  have hf : ContinuousAt F w₀ := by
    have hcont : ContinuousAt (cayleyInv L.upper L.centre) (v w₀) := by
      apply continuousOn_cayleyInv.continuousAt
      exact (isOpen_lt continuous_const continuous_im).mem_nhds (hv _ hw₀)
    exact hcont.comp hvc
  have hv₀ : ‖F w₀‖ < 1 := norm_cayleyInv_lt L.upper_norm (hv _ hw₀)
  obtain ⟨s, -, -, hloc⟩ := hp.localInv _ hv₀
  have hN : ∀ᶠ w in 𝓝 w₀, w ∈ dilAnnulus ℓ ∧ s (p (F w)) = F w := by
    filter_upwards [hD.mem_nhds hw₀, hf.tendsto.eventually hloc] with w hwd hws
    exact ⟨hwd, hws⟩
  refine ⟨{w | w ∈ dilAnnulus ℓ ∧ s (p (F w)) = F w}, hN, ?_⟩
  have hpF (w : ℂ) (hw : w ∈ dilAnnulus ℓ) :
      MS.IsHoloDiscCover.annProj p L.upper L.centre ℓ w = p (F w) := by
    calc
      _ = MS.IsHoloDiscCover.annProj p L.upper L.centre ℓ (hqMap ℓ (v w)) :=
        congrArg (MS.IsHoloDiscCover.annProj p L.upper L.centre ℓ) (hqMap_branch hℓ θ hw).symm
      _ = _ := MS.IsHoloDiscCover.annProj_hqMap (isDiskAutPlus_mapsTo_disk _ L.automorphism)
        L.deck_projects L.upper_norm L.multiplier_pos L.multiplier_ne_one L.change_coordinate (hv _ hw)
  intro w hw w' hw' he
  rw [hpF _ hw.1, hpF _ hw'.1] at he
  have hF : F w = F w' := hw.2.symm.trans ((congrArg s he).trans hw'.2)
  have hV : v w = v w' := by
    rw [← cayleyAt_cayleyInv L.upper_norm (hv _ hw.1),
      ← cayleyAt_cayleyInv L.upper_norm (hv _ hw'.1)]
    exact congrArg (fun z => cayleyAt L.upper z - (L.centre : ℂ)) hF
  rw [← hqMap_branch hℓ θ hw.1, ← hqMap_branch hℓ θ hw'.1]
  exact congrArg (hqMap ℓ) hV

omit [ChartedSpace ℂ X] in
private theorem branch_axis_coordinates (L : DilationLift p γ) {w : ℂ}
    (hw : w ∈ sphere (0 : ℂ) ‖hqMap |Real.log L.multiplier| I‖) :
    let v := branch |Real.log L.multiplier| 0 w
    v.im > 0 ∧ (cayleyAt L.upper (cayleyInv L.upper L.centre v)).re = L.centre := by
  let ℓ := |Real.log L.multiplier|
  have hℓ : 0 < ℓ := abs_pos.2 (Real.log_ne_zero_of_pos_of_ne_one L.multiplier_pos L.multiplier_ne_one)
  have hI : hqMap ℓ I ∈ dilAnnulus ℓ := hqMap_mem hℓ (show 0 < I.im by simp)
  let v := branch ℓ 0 w
  have hNorm := mem_sphere_zero_iff_norm.1 hw
  have hD : w ∈ dilAnnulus ℓ := ⟨hNorm.symm ▸ hI.1, hNorm.symm ▸ hI.2⟩
  have hIm : 0 < v.im := branch_mem hℓ 0 hD
  refine ⟨hIm, ?_⟩
  rw [← hqMap_branch hℓ 0 hD, norm_hqMap hℓ, norm_hqMap hℓ] at hNorm
  have hArg₀ := Real.exp_injective hNorm
  have hπ : 0 < (2 : ℝ) * Real.pi / ℓ := div_pos (by positivity) hℓ
  have hArg : arg v = arg I := by
    apply mul_left_cancel₀ hπ.ne'
    dsimp [v]
    linear_combination -hArg₀
  have hn := ne_zero_of_mem_upperHalf' hIm
  have hcos := Complex.cos_arg hn
  rw [hArg, arg_I, Real.cos_pi_div_two] at hcos
  have hvRe := (div_eq_zero_iff.1 hcos.symm).resolve_right (norm_ne_zero_iff.2 hn)
  have ht := congrArg Complex.re (cayleyAt_cayleyInv (x := L.centre) L.upper_norm hIm)
  simpa only [sub_re, ofReal_re, hvRe, sub_eq_zero] using ht

private theorem annProj_injOn_axis_circle
    (L : DilationLift p γ) (hp : MS.IsHoloDiscCover (A : Set X) p) (hs : IsSimpleLoop γ) :
    InjOn (MS.IsHoloDiscCover.annProj p L.upper L.centre |Real.log L.multiplier|)
      (sphere (0 : ℂ) ‖hqMap |Real.log L.multiplier| I‖) := by
  let ℓ := |Real.log L.multiplier|
  have hℓ : 0 < ℓ := abs_pos.2 (Real.log_ne_zero_of_pos_of_ne_one L.multiplier_pos L.multiplier_ne_one)
  have hI : hqMap ℓ I ∈ dilAnnulus ℓ := hqMap_mem hℓ (show 0 < I.im by simp)
  let v (w : ℂ) := branch ℓ 0 w
  let z (w : ℂ) := cayleyInv L.upper L.centre (v w)
  have hD (w : ℂ) (hw : w ∈ sphere (0 : ℂ) ‖hqMap ℓ I‖) : w ∈ dilAnnulus ℓ := by
    rw [mem_sphere_zero_iff_norm] at hw
    exact ⟨hw.symm ▸ hI.1, hw.symm ▸ hI.2⟩
  have hIm (w : ℂ) (hw : w ∈ sphere (0 : ℂ) ‖hqMap ℓ I‖) : 0 < (v w).im :=
    (branch_axis_coordinates L hw).1
  have hAxis (w : ℂ) (hw : w ∈ sphere (0 : ℂ) ‖hqMap ℓ I‖) :
      (cayleyAt L.upper (z w)).re = L.centre := (branch_axis_coordinates L hw).2
  intro w hw w' hw' he
  have hzw : ‖z w‖ < 1 := norm_cayleyInv_lt L.upper_norm (hIm w hw)
  have hzw' : ‖z w'‖ < 1 := norm_cayleyInv_lt L.upper_norm (hIm w' hw')
  have hpw : p (z w) = p (z w') := he
  obtain ⟨g, hg, hgz, hgp⟩ := hp.exists_deck hzw hzw' hpw
  obtain ⟨j, hj⟩ := L.eqOn_dilDeck_of_meeting_axis_translate hp hs hg hgp hzw (hAxis w hw)
    (by rw [hgz]; exact hAxis w' hw')
  have h := MS.IsHoloDiscCover.hqMap_dilDeck (x := L.centre)
    L.upper_norm L.multiplier_pos L.multiplier_ne_one j (hIm w hw)
  change hqMap ℓ (cayleyAt L.upper (dilDeck L.upper L.centre L.multiplier j (z w)) - L.centre) =
    hqMap ℓ (v w) at h
  rw [← hj (mem_ball_zero_iff.2 hzw), hgz] at h
  change hqMap ℓ (cayleyAt L.upper (cayleyInv L.upper L.centre (v w')) - L.centre) = _ at h
  rw [cayleyAt_cayleyInv L.upper_norm (hIm w' hw'), hqMap_branch hℓ 0 (hD w' hw'),
    hqMap_branch hℓ 0 (hD w hw)] at h
  exact h.symm

/-- Every open neighbourhood of the projected axis contains a
conformal annulus in the free homotopy class of the original loop. -/
theorem exists_confAnnulus_inside_of_axis_subset
    (L : DilationLift p γ) (hp : MS.IsHoloDiscCover (A : Set X) p) (hs : IsSimpleLoop γ)
    {W : Set X} (hW : IsOpen W)
    (hAxis : p '' {z | ‖z‖ < 1 ∧ (cayleyAt L.upper z).re = L.centre} ⊆ W) :
    ∃ B : ConfAnnulus X, B.r₂ ≤ 1 ∧ B.e '' B.dom ⊆ W ∧
      ∃ hP : ∀ z ∈ B.dom, B.e z ∈ puncturedOpens A,
        (B.toOpens (puncturedOpens A) hP).HasCore γ := by
  let ℓ := |Real.log L.multiplier|
  have hℓ : 0 < ℓ := abs_pos.2 (Real.log_ne_zero_of_pos_of_ne_one L.multiplier_pos L.multiplier_ne_one)
  let ρ := ‖hqMap ℓ I‖
  have hI : hqMap ℓ I ∈ dilAnnulus ℓ := hqMap_mem hℓ (show 0 < I.im by simp)
  have hρ : 0 < ρ := (Real.exp_pos _).trans hI.1
  let F := MS.IsHoloDiscCover.annProj p L.upper L.centre ℓ
  have hD : sphere (0 : ℂ) ρ ⊆ dilAnnulus ℓ := by
    intro w hw
    have hn := mem_sphere_zero_iff_norm.1 hw
    exact ⟨hn.symm ▸ hI.1, hn.symm ▸ hI.2⟩
  have hFD (w : ℂ) (hw : w ∈ dilAnnulus ℓ) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F w :=
    hp.annProj_mdifferentiableAt (isDiskAutPlus_mapsTo_disk _ L.automorphism)
      L.deck_projects L.upper_norm L.multiplier_pos L.multiplier_ne_one L.change_coordinate hw
  obtain ⟨U, hU, hsub, hinj⟩ := exists_open_injOn_of_compact (isCompact_sphere (0 : ℂ) ρ)
    (annProj_injOn_axis_circle L hp hs) (fun _ h => (hFD _ (hD h)).continuousAt)
    (fun _ h => locally_injective_annProj L hp (hD h))
  have hDopen : IsOpen (dilAnnulus ℓ) := isOpen_annulus _ _
  have hFCont : ContinuousOn F (dilAnnulus ℓ) :=
    fun w hw => (hFD w hw).continuousAt.continuousWithinAt
  have hPre : IsOpen (dilAnnulus ℓ ∩ F ⁻¹' W) := hFCont.isOpen_inter_preimage hDopen hW
  have hCore : sphere (0 : ℂ) ρ ⊆ dilAnnulus ℓ ∩ F ⁻¹' W := by
    intro w hw
    have ⟨hIm, hRe⟩ := branch_axis_coordinates L hw
    refine ⟨hD hw, hAxis ?_⟩
    exact mem_image_of_mem _ ⟨norm_cayleyInv_lt L.upper_norm hIm, hRe⟩
  obtain ⟨r, R, hr, hrρ, hρR, hR₀⟩ := exists_round_annulus_subset_open_of_sphere_subset
    (hU.inter hPre) hρ (subset_inter hsub hCore)
  have hρ₁ : ρ < 1 := hI.2
  have hρmin : ρ < min R 1 := lt_min hρR hρ₁
  have hR : annulus r (min R 1) ⊆ U ∩ (dilAnnulus ℓ ∩ F ⁻¹' W) :=
    (annulus_subset_annulus le_rfl (min_le_left R 1)).trans hR₀
  let B : ConfAnnulus X :=
    { r₁ := r
      r₂ := min R 1
      pos := hr
      lt := hrρ.trans hρmin
      e := F
      inj := hinj.mono (fun _ hz => (hR hz).1)
      holo := fun w hw => hFD w (hR hw).2.1 }
  have hP (w : ℂ) (hw : w ∈ B.dom) : B.e w ∈ puncturedOpens A :=
    hp.not_mem _ (norm_cayleyInv_lt L.upper_norm (branch_mem hℓ 0 (hR hw).2.1))
  let E := B.toOpens (puncturedOpens A) hP
  let c : C(Circle, ℂ) :=
    ⟨fun z => (B.coreRadius : ℂ) * (z : ℂ), continuous_const.mul continuous_subtype_val⟩
  have hrad := B.pos.trans B.coreRadius_mem.1
  have hc : Function.Injective c := fun _ _ h => Subtype.ext
    (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hrad.ne') h)
  have hcA (t : Circle) : c t ∈ dilAnnulus ℓ := (hR (B.mem_dom_of_norm B.coreRadius_mem t)).2.1
  have hCr : range c = sphere (0 : ℂ) B.coreRadius := range_complex_mul_circle hrad
  have hc0 : (0 : ℂ) ∈ filledHull (range c) := by
    rw [hCr, filledHull_sphere _ hrad.le]
    exact mem_closedBall_self hrad.le
  have hcoe (t : Circle) : (E.core t : X) = F (c t) :=
    ConfAnnulus.val_toOpens_e B _ hP (B.mem_dom_of_norm B.coreRadius_mem t)
  have hE : E.HasCore γ := hp.annProj_loop_homotopic (isDiskAutPlus_mapsTo_disk _ L.automorphism)
    L.deck_projects L.upper_norm L.multiplier_pos L.multiplier_ne_one L.change_coordinate
    γ L.projects L.step c hc hcA hc0 E.core hcoe
  refine ⟨B, min_le_right _ _, ?_, hP, hE⟩
  rintro y ⟨w, hw, hy⟩
  rw [← hy]
  exact (hR hw).2.2

/-- An essential nonperipheral simple loop with a dilation lift
has positive annular modulus. -/
theorem curveMod_pos (L : DilationLift p γ) (hp : MS.IsHoloDiscCover (A : Set X) p)
    (hs : IsSimpleLoop γ) : 0 < curveMod γ := by
  obtain ⟨B, -, -, hP, hE⟩ := L.exists_confAnnulus_inside_of_axis_subset hp hs
    isOpen_univ (subset_univ _)
  let E := B.toOpens (puncturedOpens A) hP
  have hpos : 0 < E.mod := by
    rw [E.mod_eq, ENNReal.ofReal_pos]
    exact div_pos (Real.log_pos ((one_lt_div E.pos).2 E.lt)) (by positivity)
  exact hpos.trans_le (E.mod_le_curveMod hE)

end Thurston.DilationLift
