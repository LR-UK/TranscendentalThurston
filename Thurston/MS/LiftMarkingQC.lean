module

public import Thurston.MS.LiftMarking
public import Thurston.MS.LiftHomotopy
public import Thurston.MS.LiftFixesCircle
public import Thurston.MS.EarleMcMullenEquivariant
public import Thurston.Teichmuller.QC

@[expose] public section

/-! # The lift of a quasiconformal marking change, and its equivariant isotopy

Let `X` be a compact Riemann surface, `A ⊂ X` finite, `π` a holomorphic covering of `X ∖ A` by
the unit disc (`IsHoloDiscCover A π`), and `h : X ≃ₜ X` a `K`-quasiconformal homeomorphism
isotopic to the identity relative to `A`. Let `F` be the time-`1` lift of the isotopy
(`exists_lift_of_isotopicToIdRel`).

* **Local QC** (`exists_isKQC_nhd`). Near `w ∈ Δ`, `F = ψ⁻¹ ∘ (φ_y ∘ h ∘ φ_x⁻¹) ∘ φ` with
  `φ = φ_x ∘ π` near `w` and `ψ = φ_y ∘ π` near `F w` conformal (charts `φ_x`, `φ_y` at
  `x = π w`, `y = h x`). The middle factor is the `K`-q.c. local expression of `h`, so `F` is
  `K`-q.c. near `w` (Li–Zhong `thm7_1_comp`, `isKQC_one_of_conformal`).
* **Local to global** (`isKQC_of_local_lift`): Li–Zhong `s13x_removable` with empty exceptional
  set.
* **Boundary extension** (`exists_isQCDiscHomeo_lift`): Li–Zhong `s13x_disc_extension`, then the
  finite part `abR_t_fin` of the extension, as in `BeltramiPath.lean`.
* **Assembly** (`exists_equivariant_isotopy_of_hasDeckLift`): `F = id` on the circle
  (`lift_eq_self_on_circle`); the Earle–McMullen isotopy from the identity to `F` commutes with
  every deck transformation of `π` (`exists_earleMcMullen_isotopy_comm`).
-/

open Set Metric Filter Topology Complex LiZhongQC
open scoped Manifold ContDiff

noncomputable section

namespace Thurston.MS

namespace IsHoloDiscCover

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] {A : Set X}
  {π : ℂ → X} (hπ : IsHoloDiscCover A π)
include hπ

/-- Small neighbourhoods of a point of `Δ` on which `φ_x ∘ π` is conformal, for a chart `φ_x`
whose source contains the image of the point. -/
theorem exists_chart_nhd {w : ℂ} (hw : ‖w‖ < 1) (x : X) (hx : π w ∈ (chartAt ℂ x).source)
    {N : Set ℂ} (hN : N ∈ 𝓝 w) :
    ∃ U ⊆ N, IsOpen U ∧ w ∈ U ∧ U ⊆ ball 0 1 ∧ MapsTo π U (chartAt ℂ x).source ∧
      IsConformalOnto (chartAt ℂ x ∘ π) U ((chartAt ℂ x ∘ π) '' U) := by
  obtain ⟨s, -, -, hsπ⟩ := hπ.localInv w hw
  have hball : ball (0 : ℂ) 1 ∈ 𝓝 w := isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hw)
  have hsrc : π ⁻¹' (chartAt ℂ x).source ∈ 𝓝 w :=
    (hπ.continuousAt hw).preimage_mem_nhds ((chartAt ℂ x).open_source.mem_nhds hx)
  obtain ⟨U, hUsub, hUo, hwU⟩ :=
    _root_.mem_nhds_iff.1 (inter_mem (inter_mem (inter_mem hN hball) hsrc) hsπ)
  refine ⟨U, fun z hz => (hUsub hz).1.1.1, hUo, hwU, fun z hz => (hUsub hz).1.1.2,
    fun z hz => (hUsub hz).1.2, ⟨?_, ?_, rfl⟩⟩
  · intro z hz
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 (hUsub hz).1.1.2
    have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (extChartAt 𝓘(ℂ) x ∘ π) z :=
      (mdifferentiableAt_extChartAt (hUsub hz).1.2).comp z (hπ.mdiff z hz1)
    rw [mdifferentiableAt_iff_differentiableAt] at h1
    exact h1.differentiableWithinAt
  · intro a ha b hb hab
    have h := (chartAt ℂ x).injOn (hUsub ha).1.2 (hUsub hb).1.2 hab
    have ea : s (π a) = a := (hUsub ha).2
    have eb : s (π b) = b := (hUsub hb).2
    rw [← ea, ← eb, h]

variable {K : ℝ} {h : X ≃ₜ X} (hK : Thurston.IsKQuasiconformal K h) {F : ℂ → ℂ}
  (hFc : ContinuousOn F (ball 0 1)) (hFΔ : ∀ w : ℂ, ‖w‖ < 1 → ‖F w‖ < 1)
  (hFπ : ∀ w : ℂ, ‖w‖ < 1 → π (F w) = h (π w))
include hK hFc hFΔ hFπ

/-- **Local quasiconformality of the lift.** -/
theorem exists_isKQC_nhd {w : ℂ} (hw : ‖w‖ < 1) :
    ∃ U : Set ℂ, IsOpen U ∧ w ∈ U ∧ U ⊆ ball 0 1 ∧ IsKQC F U K := by
  set x := π w
  set y := h x
  have hy : π (F w) ∈ (chartAt ℂ y).source := by
    rw [hFπ w hw]; exact mem_chart_source ℂ y
  obtain ⟨V, -, hVo, hFwV, -, -, hψ⟩ := hπ.exists_chart_nhd (hFΔ w hw) y hy univ_mem
  have hball : ball (0 : ℂ) 1 ∈ 𝓝 w := isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hw)
  have hN1 : F ⁻¹' V ∈ 𝓝 w := (hFc.continuousAt hball).preimage_mem_nhds (hVo.mem_nhds hFwV)
  have hN2 : π ⁻¹' (h ⁻¹' (chartAt ℂ y).source) ∈ 𝓝 w :=
    (hπ.continuousAt hw).preimage_mem_nhds (h.continuous.continuousAt.preimage_mem_nhds
      ((chartAt ℂ y).open_source.mem_nhds (mem_chart_source ℂ y)))
  obtain ⟨U, hUN, hUo, hwU, hUΔ, hUsrc, hφ⟩ :=
    hπ.exists_chart_nhd hw x (mem_chart_source ℂ x) (inter_mem hN1 hN2)
  set φ := chartAt ℂ x ∘ π
  set ψ := chartAt ℂ y ∘ π
  have hW₁o : IsOpen (φ '' U) := hφ.isOpen hUo
  have hW₁ : φ '' U ⊆ Thurston.localDomain (⇑h) x := by
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨(chartAt ℂ x).map_source (hUsrc hu), ?_⟩
    show h ((chartAt ℂ x).symm (chartAt ℂ x (π u))) ∈ (chartAt ℂ (h x)).source
    rw [(chartAt ℂ x).left_inv (hUsrc hu)]
    exact (hUN hu).2
  have h2 : IsKQC (Thurston.localExpr (⇑h) x) (φ '' U) K :=
    nx_isKQC_restrict (hK.2 x) hW₁o hW₁
  have hloc : ∀ u ∈ U, Thurston.localExpr (⇑h) x (φ u) = ψ (F u) := by
    intro u hu
    show chartAt ℂ (h x) (h ((chartAt ℂ x).symm (chartAt ℂ x (π u)))) = chartAt ℂ y (π (F u))
    rw [(chartAt ℂ x).left_inv (hUsrc hu), hFπ u (mem_ball_zero_iff.1 (hUΔ hu))]
  have hsub2 : Thurston.localExpr (⇑h) x '' (φ '' U) ⊆ ψ '' V := by
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨F u, (hUN hu).1, (hloc u hu).symm⟩
  have h1 : IsKQC φ U 1 := isKQC_one_of_conformal hUo hφ
  have h3 : IsKQC (Function.invFunOn ψ V) (ψ '' V) 1 :=
    isKQC_one_of_conformal (hψ.isOpen hVo) (hψ.symm hVo)
  have h12 := thm7_1_comp h1 h2 subset_rfl
  have h123 := thm7_1_comp h12 h3 (by rw [image_comp]; exact hsub2)
  rw [one_mul, mul_one] at h123
  refine ⟨U, hUo, hwU, hUΔ, ad_isKQC_congr h123 fun u hu => ?_⟩
  show F u = Function.invFunOn ψ V (Thurston.localExpr (⇑h) x (φ u))
  rw [hloc u hu, hψ.2.1.leftInvOn_invFunOn (hUN hu).1]

/-- **Local to global**: a homeomorphism of `Δ` which lifts a `K`-q.c. map is `K`-q.c. -/
theorem isKQC_of_local_lift (hFinj : InjOn F (ball 0 1)) (hFimg : F '' ball 0 1 = ball 0 1)
    (hinv : ContinuousOn (Function.invFunOn F (ball 0 1)) (ball 0 1)) :
    IsKQC F (ball 0 1) K := by
  refine s13x_removable (L := ∅) isOpen_ball hK.1 ⟨hFc, hFinj, rfl, by rw [hFimg]; exact hinv⟩
    MeasureTheory.measure_empty (Eventually.of_forall fun _ => by simp) (Eventually.of_forall fun _ => by simp)
    fun z hz => ?_
  obtain ⟨U, hUo, hzU, hUΔ, hU⟩ :=
    hπ.exists_isKQC_nhd hK hFc hFΔ hFπ (mem_ball_zero_iff.1 hz.1)
  exact ⟨U, hUo, hzU, hUΔ, hU⟩

end IsHoloDiscCover

/-- **T2: the lift of a `K`-q.c. marking change isotopic to the identity rel `A`** is (after
extension to the circle) a `K`-q.c. homeomorphism of the closed disc, covering `h` on `Δ` and
commuting with the deck transformations of `π` on `Δ`. -/
theorem exists_isQCDiscHomeo_lift {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] {A : Set X} {π : ℂ → X} (hπ : IsHoloDiscCover A π) {K : ℝ}
    {h : X ≃ₜ X} (hK : Thurston.IsKQuasiconformal K h) (hlift : HasDeckLift π h) :
    ∃ F : ℂ → ℂ, IsQCDiscHomeo K F ∧ (∀ w : ℂ, ‖w‖ < 1 → π (F w) = h (π w)) ∧
      (∀ γ : ℂ → ℂ, IsDiskAutPlus γ → (∀ w : ℂ, ‖w‖ < 1 → π (γ w) = π w) →
        ∀ w : ℂ, ‖w‖ < 1 → F (γ w) = γ (F w)) := by
  obtain ⟨F, G, hFc, hGc, hFΔ, hGΔ, hGF, hFG, hFπ, hdeck⟩ := hlift
  have hinj : InjOn F (ball 0 1) := fun a ha b hb hab => by
    rw [← hGF a (mem_ball_zero_iff.1 ha), hab, hGF b (mem_ball_zero_iff.1 hb)]
  have himg : F '' ball 0 1 = ball 0 1 := by
    refine Subset.antisymm ?_ fun v hv => ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact mem_ball_zero_iff.2 (hFΔ z (mem_ball_zero_iff.1 hz))
    · exact ⟨G v, mem_ball_zero_iff.2 (hGΔ v (mem_ball_zero_iff.1 hv)),
        hFG v (mem_ball_zero_iff.1 hv)⟩
  have hinvc : ContinuousOn (Function.invFunOn F (ball 0 1)) (ball 0 1) := by
    refine hGc.congr fun v hv => ?_
    have hv1 := mem_ball_zero_iff.1 hv
    conv_lhs => rw [← hFG v hv1]
    exact hinj.leftInvOn_invFunOn (mem_ball_zero_iff.2 (hGΔ v hv1))
  have hQC : IsKQC F (ball 0 1) K :=
    hπ.isKQC_of_local_lift hK hFc hFΔ hFπ hinj himg hinvc
  obtain ⟨H, hH⟩ := s13x_disc_extension (h := F) ⟨K, hQC⟩ himg
  have heq : EqOn (abR_t_fin H) F (ball 0 1) := fun z hz => abR_t_fin_eq hH hz
  have hlt : ∀ w : ℂ, ‖w‖ < 1 → abR_t_fin H w = F w := fun w hw =>
    heq (mem_ball_zero_iff.2 hw)
  refine ⟨abR_t_fin H, ⟨abR_t_fin_continuousOn hH, abR_t_fin_injOn hH, ?_, ?_, ?_⟩,
    fun w hw => by rw [hlt w hw]; exact hFπ w hw, fun γ hγ hγπ w hw => ?_⟩
  · refine Subset.antisymm ?_ fun w hw => ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact mem_closedBall_zero_iff.2 (abR_t_fin_spec hH (mem_closedBall_zero_iff.1 hz)).2
    · obtain ⟨z, hz, hzw⟩ := abR_t_fin_surj hH (mem_closedBall_zero_iff.1 hw)
      exact ⟨z, mem_closedBall_zero_iff.2 hz, hzw⟩
  · rw [heq.image_eq]; exact himg
  · exact ad_isKQC_congr hQC heq
  · rw [hlt _ (isDiskAutPlus_mapsTo_disk γ hγ w hw), hlt w hw]
    exact hdeck γ hγ hγπ w hw

/-- **The equivariant isotopy of the lift of a marking change.** Let `X` be a compact Riemann
surface, `A ⊂ X` finite, `π` a holomorphic covering of `X ∖ A` by the disc, and `h` a `K`-q.c.
homeomorphism of `X` isotopic to the identity relative to `A`. Then `h` has a lift `F` to the
closed disc (`π ∘ F = h ∘ π` on `Δ`) which is a `K`-q.c. homeomorphism of the closed disc, fixes
the circle pointwise and commutes with the deck transformations of `π`; and the Earle–McMullen
isotopy `H` from the identity to `F` has all the properties of
`exists_earleMcMullen_isotopy_comm`, with every `H_t` commuting with every deck transformation of
`π` on the closed disc. -/
theorem exists_equivariant_isotopy_of_hasDeckLift {X : Type*} [TopologicalSpace X]
    [T2Space X] [CompactSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] {A : Set X}
    (hA : A.Finite) {π : ℂ → X} (hπ : IsHoloDiscCover A π) {K : ℝ} {h : X ≃ₜ X}
    (hK : Thurston.IsKQuasiconformal K h) (hlift : HasDeckLift π h) :
    ∃ (F : ℂ → ℂ) (K' : ℝ) (a : unitInterval → ℂ → ℂ) (ψ : C(unitInterval, C(Circle, Circle)))
      (H : unitInterval → ℂ → ℂ),
      IsQCDiscHomeo K F ∧
      (∀ w : ℂ, ‖w‖ < 1 → π (F w) = h (π w)) ∧
      (∀ ζ : ℂ, ‖ζ‖ = 1 → F ζ = ζ) ∧
      (∀ γ : ℂ → ℂ, IsDiskAutPlus γ → (∀ w : ℂ, ‖w‖ < 1 → π (γ w) = π w) →
        ∀ z : ℂ, ‖z‖ ≤ 1 → F (γ z) = γ (F z)) ∧
      (∀ t, IsQCDiscHomeo K' (a t)) ∧
      ContinuousOn (fun p : unitInterval × ℂ => a p.1 p.2) (univ ×ˢ closedBall 0 1) ∧
      (∀ t (ζ : Circle), ((ψ t ζ : Circle) : ℂ) = discInv (a t) ζ) ∧
      (∀ t, H t = correction (a t) (ψ t)) ∧
      ContinuousOn (fun p : unitInterval × ℂ => H p.1 p.2) (univ ×ˢ closedBall 0 1) ∧
      (∀ t, IsDiscHomeo (H t)) ∧
      ContinuousOn (fun p : unitInterval × ℂ => Function.invFunOn (H p.1) (closedBall 0 1) p.2)
        (univ ×ˢ closedBall 0 1) ∧
      (∀ t (ζ : ℂ), ‖ζ‖ = 1 → H t ζ = ζ) ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 → H 0 z = z) ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 → H 1 z = F z) ∧
      (∃ C : ℝ, ∀ t (z : ℂ), ‖z‖ < 1 →
        TauCeti.hyperbolicDist z (H t z) ≤ C ∧
        TauCeti.hyperbolicDist z (Function.invFunOn (H t) (closedBall 0 1) z) ≤ C) ∧
      IsKQC (H 1) (ball 0 1) K ∧
      (∀ γ : ℂ → ℂ, IsDiskAutPlus γ → (∀ w : ℂ, ‖w‖ < 1 → π (γ w) = π w) →
        ∀ t (z : ℂ), ‖z‖ ≤ 1 → H t (γ z) = γ (H t z)) := by
  obtain ⟨F, hF, hFπ, hFdeck⟩ := exists_isQCDiscHomeo_lift hπ hK hlift
  have hFb : ∀ ζ : ℂ, ‖ζ‖ = 1 → F ζ = ζ := fun ζ hζ =>
    lift_eq_self_on_circle hA hπ hF.1 (fun w hw => hF.norm_lt_one hw) hFdeck hζ
  have hFdeck' : ∀ γ : ℂ → ℂ, IsDiskAutPlus γ → (∀ w : ℂ, ‖w‖ < 1 → π (γ w) = π w) →
      ∀ z : ℂ, ‖z‖ ≤ 1 → F (γ z) = γ (F z) := by
    intro γ hγ hγπ z hz
    refine eqOn_closedBall_of_eqOn_ball (f := fun z => F (γ z)) (g := fun z => γ (F z))
      ?_ ?_ ?_ (mem_closedBall_zero_iff.2 hz)
    · exact hF.1.comp (diskAutPlus_continuousOn hγ) fun w hw =>
        mem_closedBall_zero_iff.2 (diskAutPlus_norm_le_one hγ (mem_closedBall_zero_iff.1 hw))
    · exact (diskAutPlus_continuousOn hγ).comp hF.1 fun w hw =>
        mem_closedBall_zero_iff.2 (hF.norm_le_one (mem_closedBall_zero_iff.1 hw))
    · intro w hw
      exact hFdeck γ hγ hγπ w (mem_ball_zero_iff.1 hw)
  obtain ⟨K', a, ψ, H, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ :=
    exists_earleMcMullen_isotopy_comm hF hFb
  exact ⟨F, K', a, ψ, H, hF, hFπ, hFb, hFdeck', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    h12, fun γ hγ hγπ => h13 γ hγ (hFdeck' γ hγ hγπ)⟩

end Thurston.MS
