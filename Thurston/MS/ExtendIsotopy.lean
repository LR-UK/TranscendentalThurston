module

public import Thurston.MS.Descent
public import Thurston.MS.ExtendById
public import Thurston.MS.ShrinkIsolated
public import Thurston.MS.BoundaryFix

@[expose] public section

/-! # Extension by the identity of the lifted equivariant isotopy (T4)

Setting of `Descent.lean`: `π` a holomorphic disc covering of `X ∖ A`, `H` an equivariant isotopy
of the disc with inverse `H'`, both of hyperbolic displacement at most `C`, and `g|U : U → X ∖ A`
a covering with holomorphic local inverses. The lift `k` of the descended isotopy through `g|U`
is an ambient isotopy of `U` (`descIso`).

**Shrinking at the frontier** (`shrinksAtFrontier_liftDesc`). Let `p ∈ frontier U`, and let
`π_p` be a holomorphic disc covering of `Y ∖ B` with `p ∉ B`, `U ∩ B = ∅`. For `u ∈ U` near `p`
let `ũ` be the local section of `π_p` at `u`, near a fixed `p̃` over `p`. With `w` over `g u` and
`ρ : Δ → U` lifting `π` through `g|U` with `ρ w = u`, we have `k_t u = ρ (H_t w)`. Lift `ρ`
through `π_p` to `ρ̃ : Δ → Δ` with `ρ̃ w = ũ`. Then `ρ̃` is holomorphic and omits `p̃`, so
`‖ρ̃ (H_t w) - p̃‖ ≤ 2 (‖ũ - p̃‖ / 2) ^ c` (`norm_le_of_hyperbolicDist_le`), uniformly in `t`.

**Extension** (`exists_ambientIsotopy_extendById_of_equivariant`): `AmbientIsotopy.extendById`.
-/

open Set Metric Filter Topology Complex TauCeti unitInterval
open scoped Manifold

noncomputable section

namespace Thurston.MS

/-- **Harnack estimate along a hyperbolic segment.** A holomorphic function on the disc, bounded
by `2` and without zeros, satisfies `‖f v‖ ≤ 2 (‖f w‖ / 2) ^ c` for `v` at hyperbolic distance at
most `C` from `w`, with `c = (1 - tanh C) / (1 + tanh C)`. -/
theorem norm_le_of_hyperbolicDist_le {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hne : ∀ z ∈ ball (0 : ℂ) 1, f z ≠ 0) (hB : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ 2) {w v : ℂ}
    (hw : ‖w‖ < 1) (hv : ‖v‖ < 1) {C : ℝ} (h : hyperbolicDist w v ≤ C) :
    ‖f v‖ ≤ 2 * (‖f w‖ / 2) ^ ((1 - Real.tanh C) / (1 + Real.tanh C)) := by
  have hnw : ‖-w‖ < 1 := by rwa [norm_neg]
  have hmaps : ∀ u ∈ ball (0 : ℂ) 1, diskAut (-w) u ∈ ball (0 : ℂ) 1 := fun u hu =>
    mem_ball_zero_iff.2 (diskAut_maps_disk_to_disk (-w) u hnw (mem_ball_zero_iff.1 hu))
  set F : ℂ → ℂ := fun u => f (diskAut (-w) u) with hFdef
  have hF : DifferentiableOn ℂ F (ball 0 1) := fun u hu =>
    ((hf.differentiableAt (isOpen_ball.mem_nhds (hmaps u hu))).comp u
      (diskAut_differentiableAt (-w) u hnw (mem_ball_zero_iff.1 hu).le)).differentiableWithinAt
  have hFne : ∀ u ∈ ball (0 : ℂ) 1, F u ≠ 0 := fun u hu => hne _ (hmaps u hu)
  have hFB : ∀ u ∈ ball (0 : ℂ) 1, ‖F u‖ ≤ 2 := fun u hu => hB _ (hmaps u hu)
  set u₀ := diskAut w v with hu₀
  have hvu : diskAut (-w) u₀ = v := diskAut_neg_diskAut hw hv.le
  have hp : ‖u₀‖ = pseudoHyperbolicExpr v w := by
    simp only [hu₀, diskAut, pseudoHyperbolicExpr_def]
    rfl
  have hpI := pseudoHyperbolicExpr_mem_Ioo_of_norm_lt_one hv hw
  have hu₀le : ‖u₀‖ ≤ Real.tanh C := by
    rw [hp]
    have h' : Real.artanh (pseudoHyperbolicExpr v w) ≤ C := by
      rw [← hyperbolicDist_def, hyperbolicDist_comm]
      exact h
    calc pseudoHyperbolicExpr v w = Real.tanh (Real.artanh (pseudoHyperbolicExpr v w)) :=
          (Real.tanh_artanh hpI).symm
      _ ≤ Real.tanh C := Real.tanh_strictMono.monotone h'
  have key := norm_le_of_harnack hF hFne hFB (Real.tanh_lt_one C) hu₀le
  have hF0 : F 0 = f w := by simp [hFdef, diskAut]
  have hFu : F u₀ = f v := by simp only [hFdef, hvu]
  rwa [hFu, hF0] at key

namespace IsHoloDiscCover

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {A : Set X} {π : ℂ → X}
  (hπ : IsHoloDiscCover A π) {G : I → ℂ → ℂ} (hG : IsDeckEquivIsotopy π G)
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {U : Set Y} {g : Y → X}
  (hgA : MapsTo g U Aᶜ) (hgc : IsCoveringMap (MapsTo.restrict g U Aᶜ hgA))

/-- **T4: the lifted isotopy shrinks at the frontier of `U`.** -/
theorem shrinksAtFrontier_liftDesc (hU : IsOpen U)
    (hloc : ∀ u ∈ U, ∃ s : X → Y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) s (g u) ∧
      ∀ᶠ v in 𝓝 u, s (g v) = v)
    {C : ℝ} (hdisp : ∀ t z, ‖z‖ < 1 → hyperbolicDist z (G t z) ≤ C)
    (hcomp : ∀ p ∈ frontier U, ∃ (B : Set Y) (πp : ℂ → Y), p ∉ B ∧ Disjoint U B ∧
      IsHoloDiscCover B πp) :
    ShrinksAtFrontier U fun p => hπ.liftDesc hG hgA hgc p := by
  classical
  intro p hp N hN
  obtain ⟨B, πp, hpB, hUB, hπp⟩ := hcomp p hp
  have hpU : p ∉ U := fun h => (hU.frontier_eq ▸ hp).2 h
  obtain ⟨p₀, hp₀, hπp₀⟩ := hπp.surj p hpB
  obtain ⟨s, hs, hsec, hsπ⟩ := hπp.localInv p₀ hp₀
  rw [hπp₀] at hs hsec
  have hsp : s p = p₀ := by
    have := hsπ.self_of_nhds
    rwa [hπp₀] at this
  have hN' : πp ⁻¹' N ∈ 𝓝 p₀ :=
    (hπp.continuousAt hp₀).preimage_mem_nhds (by rwa [hπp₀])
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 hN'
  set c := (1 - Real.tanh C) / (1 + Real.tanh C) with hc
  have hcpos : 0 < c := by
    have h1 := Real.tanh_lt_one C
    have h2 : -1 < Real.tanh C := by
      have := Real.tanh_lt_one (-C)
      rw [Real.tanh_neg] at this
      linarith
    exact div_pos (by linarith) (by linarith)
  set δ := 2 * (ε / 4) ^ c⁻¹ with hδ
  have hε4 : 0 ≤ ε / 4 := by positivity
  have hδpos : 0 < δ := by
    have : 0 < (ε / 4) ^ c⁻¹ := Real.rpow_pos_of_pos (by positivity) _
    positivity
  have hδc : (δ / 2) ^ c = ε / 4 := by
    rw [hδ, mul_div_cancel_left₀ _ (two_ne_zero)]
    exact Real.rpow_inv_rpow hε4 hcpos.ne'
  refine ⟨{y | ‖s y‖ < 1 ∧ πp (s y) = y} ∩ s ⁻¹' ball p₀ δ,
    inter_mem hsec (hs.continuousAt.preimage_mem_nhds (by rw [hsp]; exact ball_mem_nhds p₀ hδpos)),
    fun t u hu => ?_⟩
  obtain ⟨⟨hsu1, hsu2⟩, hsu3⟩ := hu
  obtain ⟨w, hw, hwu⟩ := hπ.surj (g u) (hgA u.2)
  have hw' : w ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hw
  obtain ⟨ρ, hρw, hρg⟩ := hπ.exists_track hgA hgc u hw hwu
  show (hπ.liftDesc hG hgA hgc (t, u) : Y) ∈ N
  rw [hπ.liftDesc_eq_track hG hgA hgc t u hw ρ hρw hρg]
  -- `ρ` as a map `ℂ → Y`
  let f : ℂ → Y := fun z => if h : z ∈ ball (0 : ℂ) 1 then (ρ ⟨z, h⟩ : Y) else p
  have hfeq : ∀ z (h : z ∈ ball (0 : ℂ) 1), f z = ρ ⟨z, h⟩ := fun z h => dite_eq_left h
  have hfc : ContinuousOn f (ball 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : (ball (0 : ℂ) 1).domRestrict f = fun z => (ρ z : Y) :=
      funext fun z => hfeq z z.2
    rw [this]
    exact continuous_subtype_val.comp ρ.continuous
  have hfU : ∀ z ∈ ball (0 : ℂ) 1, f z ∈ U := fun z hz => by
    rw [hfeq z hz]; exact (ρ _).2
  have hfB : ∀ z ∈ ball (0 : ℂ) 1, f z ∉ B := fun z hz hB =>
    Set.disjoint_left.1 hUB (hfU z hz) hB
  have hfπ : ∀ z ∈ ball (0 : ℂ) 1, g (f z) = π z := fun z hz => by
    rw [hfeq z hz]; exact hρg _
  -- `f` is holomorphic: locally it is `sg ∘ π` for a holomorphic local inverse `sg` of `g`
  have hfmd : ∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f z := by
    intro z hz
    obtain ⟨sg, hsg, hsgg⟩ := hloc (f z) (hfU z hz)
    have hzn : ball (0 : ℂ) 1 ∈ 𝓝 z := isOpen_ball.mem_nhds hz
    have hev : f =ᶠ[𝓝 z] sg ∘ π := by
      filter_upwards [(hfc.continuousAt hzn).eventually hsgg, hzn] with z' h1 h2
      rw [Function.comp_apply, ← hfπ z' h2, h1]
    have hsg' : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) sg (π z) := by rw [← hfπ z hz]; exact hsg
    exact (hsg'.comp z (hπ.mdiff z (mem_ball_zero_iff.1 hz))).congr_of_eventuallyEq hev
  -- lift `f` through `π_p`
  obtain ⟨R, hRc, hR, hRw⟩ := hπp.exists_lift isOpen_ball (convex_ball 0 1) hfc hfB hw' hsu1
    (by rw [hfeq w hw', hρw]; exact hsu2)
  have hRd : DifferentiableOn ℂ R (ball 0 1) := fun z hz =>
    (hπp.differentiableAt_of_lift (hRc.continuousAt (isOpen_ball.mem_nhds hz)) (hR z hz).1
      (by filter_upwards [isOpen_ball.mem_nhds hz] with z' hz' using (hR z' hz').2)
      (hfmd z hz)).differentiableWithinAt
  have hne : ∀ z ∈ ball (0 : ℂ) 1, R z - p₀ ≠ 0 := by
    intro z hz h
    apply hpU
    have := (hR z hz).2
    rw [sub_eq_zero.1 h, hπp₀] at this
    rw [this]
    exact hfU z hz
  have hB2 : ∀ z ∈ ball (0 : ℂ) 1, ‖R z - p₀‖ ≤ 2 := by
    intro z hz
    have h1 := (hR z hz).1
    calc ‖R z - p₀‖ ≤ ‖R z‖ + ‖p₀‖ := norm_sub_le _ _
      _ ≤ 2 := by linarith
  have hGw := hG.norm_lt t w hw
  have hmem : G t w ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hGw
  have key := norm_le_of_hyperbolicDist_le (f := fun z => R z - p₀) (hRd.sub_const p₀) hne hB2
    hw hGw (hdisp t w hw)
  rw [hRw] at key
  have hsud : ‖s u - p₀‖ ≤ δ := by
    have := hsu3
    rw [mem_preimage, mem_ball, dist_eq_norm] at this
    exact this.le
  rw [← hfeq _ hmem, ← (hR _ hmem).2]
  apply hεN
  rw [mem_ball, dist_eq_norm]
  calc ‖R (G t w) - p₀‖ ≤ 2 * (‖s u - p₀‖ / 2) ^ c := key
    _ ≤ 2 * (δ / 2) ^ c := by gcongr
    _ = ε / 2 := by rw [hδc]; ring
    _ < ε := by linarith

end IsHoloDiscCover

open IsHoloDiscCover in
/-- **T3 + T4: the equivariant isotopy, descended, lifted through `g|U` and extended by the
identity.** Let `π` be a holomorphic disc covering of `X ∖ A`, and `H`, `H'` mutually inverse
deck-equivariant isotopies of the disc starting at the identity, of hyperbolic displacement at
most `C`. Let `g|U : U → X ∖ A` be a covering map with holomorphic local inverses, `U` open, and
suppose every frontier point `p` of `U` admits a comparison disc covering `π_p` of `Y ∖ B` with
`p ∉ B` and `U ∩ B = ∅`. Then there is an ambient isotopy `K` of `Y` which is the identity off
`U`, preserves `U`, and covers the descended isotopy: `g (K_t u) = π (H_t w)` whenever
`π w = g u`; its inverse covers the descent of `H'`. In particular, if `π ∘ H_1 = h ∘ π` on the
disc, then `g ∘ K_1 = h ∘ g` on `U`. -/
theorem exists_ambientIsotopy_extendById_of_equivariant {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] {A : Set X} {π : ℂ → X} (hπ : IsHoloDiscCover A π)
    {H H' : I → ℂ → ℂ} (hH : IsDeckEquivIsotopy π H) (hH' : IsDeckEquivIsotopy π H')
    (hinv : ∀ t z, ‖z‖ < 1 → H' t (H t z) = z) (hinv' : ∀ t z, ‖z‖ < 1 → H t (H' t z) = z)
    {C : ℝ} (hdisp : ∀ t z, ‖z‖ < 1 → hyperbolicDist z (H t z) ≤ C)
    (hdisp' : ∀ t z, ‖z‖ < 1 → hyperbolicDist z (H' t z) ≤ C)
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {U : Set Y} (hU : IsOpen U)
    {g : Y → X} (hgA : MapsTo g U Aᶜ) (hgc : IsCoveringMap (MapsTo.restrict g U Aᶜ hgA))
    (hloc : ∀ u ∈ U, ∃ s : X → Y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) s (g u) ∧
      ∀ᶠ v in 𝓝 u, s (g v) = v)
    (hcomp : ∀ p ∈ frontier U, ∃ (B : Set Y) (πp : ℂ → Y), p ∉ B ∧ Disjoint U B ∧
      IsHoloDiscCover B πp) :
    ∃ K : AmbientIsotopy Y,
      (∀ t y, y ∉ U → K.toContinuousMap (t, y) = y) ∧
      (∀ t u, u ∈ U → K.toContinuousMap (t, u) ∈ U) ∧
      (∀ t u w, u ∈ U → ‖w‖ < 1 → π w = g u → g (K.toContinuousMap (t, u)) = π (H t w)) ∧
      (∀ t u w, u ∈ U → ‖w‖ < 1 → π w = g u →
        g (K.symm.toContinuousMap (t, u)) = π (H' t w)) ∧
      (∀ y, K.toContinuousMap (0, y) = y) ∧
      (∀ h : X → X, (∀ w : ℂ, ‖w‖ < 1 → π (H 1 w) = h (π w)) →
        ∀ u ∈ U, g (K.toContinuousMap (1, u)) = h (g u)) := by
  set Φ := hπ.descIso hH hgA hgc hH' hinv hinv'
  have hΦ : ShrinksAtFrontier U fun p => Φ.toContinuousMap p :=
    hπ.shrinksAtFrontier_liftDesc hH hgA hgc hU hloc hdisp hcomp
  have hΦs : ShrinksAtFrontier U fun p => Φ.symm.toContinuousMap p := by
    have : (fun p => Φ.symm.toContinuousMap p) = fun p => hπ.liftDesc hH' hgA hgc p :=
      funext (hπ.descIso_symm_apply hH hgA hgc hH' hinv hinv')
    rw [this]
    exact hπ.shrinksAtFrontier_liftDesc hH' hgA hgc hU hloc hdisp' hcomp
  set K := Φ.extendById hU hΦ hΦs
  have hKU : ∀ t u (hu : u ∈ U), K.toContinuousMap (t, u) =
      hπ.liftDesc hH hgA hgc (t, ⟨u, hu⟩) := fun t u hu =>
    ExtendById.apply_of_mem hU Φ hΦ hΦs t hu
  have hcov : ∀ t u w, u ∈ U → ‖w‖ < 1 → π w = g u →
      g (K.toContinuousMap (t, u)) = π (H t w) := by
    intro t u w hu hw hwu
    rw [hKU t u hu]
    exact hπ.map_liftDesc_eq hH hgA hgc t ⟨u, hu⟩ hw hwu
  refine ⟨K, fun t y hy => ExtendById.apply_of_not_mem hU Φ hΦ hΦs t hy,
    fun t u hu => by rw [hKU t u hu]; exact Subtype.property _, hcov, ?_,
    fun y => K.map_zero_left y, ?_⟩
  · intro t u w hu hw hwu
    set v := hπ.liftDesc hH' hgA hgc (t, ⟨u, hu⟩)
    have hKv : K.toContinuousMap (t, v) = u := by
      rw [hKU t v v.2]
      exact congrArg Subtype.val (hπ.liftDesc_comp_eq_self hH' hgA hgc hH hinv' t ⟨u, hu⟩)
    have hsymm : K.symm.toContinuousMap (t, u) = v := by
      rw [← hKv]
      exact K.symm_apply_apply_slice t _
    rw [hsymm]
    exact hπ.map_liftDesc_eq hH' hgA hgc t ⟨u, hu⟩ hw hwu
  · intro h hh u hu
    obtain ⟨w, hw, hwu⟩ := hπ.surj (g u) (hgA hu)
    rw [hcov 1 u w hu hw hwu, hh w hw, hwu]


/-- **Extension by the identity when the frontier consists of punctures** (no comparison
surfaces needed; `shrinksAtFrontier_of_punctured`). -/
theorem exists_ambientIsotopy_extendById_of_equivariant_punctured {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] {A : Set X} {π : ℂ → X} (hπ : IsHoloDiscCover A π)
    {H H' : I → ℂ → ℂ} (hH : IsDeckEquivIsotopy π H) (hH' : IsDeckEquivIsotopy π H')
    (hinv : ∀ t z, ‖z‖ < 1 → H' t (H t z) = z) (hinv' : ∀ t z, ‖z‖ < 1 → H t (H' t z) = z)
    {C : ℝ} (hdisp : ∀ t z, ‖z‖ < 1 → hyperbolicDist z (H t z) ≤ C)
    (hdisp' : ∀ t z, ‖z‖ < 1 → hyperbolicDist z (H' t z) ≤ C)
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] {U : Set Y} (hU : IsOpen U)
    {g : Y → X} (hgA : MapsTo g U Aᶜ) (hgc : IsCoveringMap (MapsTo.restrict g U Aᶜ hgA))
    (hloc : ∀ u ∈ U, ∃ s : X → Y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) s (g u) ∧
      ∀ᶠ v in 𝓝 u, s (g v) = v)
    (hpunct : ∀ p ∈ frontier U, ∀ᶠ y in 𝓝[≠] p, y ∈ U) :
    ∃ K : AmbientIsotopy Y,
      (∀ t y, y ∉ U → K.toContinuousMap (t, y) = y) ∧
      (∀ t u, u ∈ U → K.toContinuousMap (t, u) ∈ U) ∧
      (∀ t u w, u ∈ U → ‖w‖ < 1 → π w = g u → g (K.toContinuousMap (t, u)) = π (H t w)) ∧
      (∀ t u w, u ∈ U → ‖w‖ < 1 → π w = g u →
        g (K.symm.toContinuousMap (t, u)) = π (H' t w)) ∧
      (∀ y, K.toContinuousMap (0, y) = y) ∧
      (∀ h : X → X, (∀ w : ℂ, ‖w‖ < 1 → π (H 1 w) = h (π w)) →
        ∀ u ∈ U, g (K.toContinuousMap (1, u)) = h (g u)) := by
  set Φ := hπ.descIso hH hgA hgc hH' hinv hinv'
  have hΦ : ShrinksAtFrontier U fun p => Φ.toContinuousMap p :=
    shrinksAtFrontier_of_punctured hU Φ hpunct
  have hΦs : ShrinksAtFrontier U fun p => Φ.symm.toContinuousMap p :=
    shrinksAtFrontier_of_punctured hU Φ.symm hpunct
  set K := Φ.extendById hU hΦ hΦs
  have hKU : ∀ t u (hu : u ∈ U), K.toContinuousMap (t, u) =
      hπ.liftDesc hH hgA hgc (t, ⟨u, hu⟩) := fun t u hu =>
    ExtendById.apply_of_mem hU Φ hΦ hΦs t hu
  have hcov : ∀ t u w, u ∈ U → ‖w‖ < 1 → π w = g u →
      g (K.toContinuousMap (t, u)) = π (H t w) := by
    intro t u w hu hw hwu
    rw [hKU t u hu]
    exact hπ.map_liftDesc_eq hH hgA hgc t ⟨u, hu⟩ hw hwu
  refine ⟨K, fun t y hy => ExtendById.apply_of_not_mem hU Φ hΦ hΦs t hy,
    fun t u hu => by rw [hKU t u hu]; exact Subtype.property _, hcov, ?_,
    fun y => K.map_zero_left y, ?_⟩
  · intro t u w hu hw hwu
    set v := hπ.liftDesc hH' hgA hgc (t, ⟨u, hu⟩)
    have hKv : K.toContinuousMap (t, v) = u := by
      rw [hKU t v v.2]
      exact congrArg Subtype.val (hπ.liftDesc_comp_eq_self hH' hgA hgc hH hinv' t ⟨u, hu⟩)
    have hsymm : K.symm.toContinuousMap (t, u) = v := by
      rw [← hKv]
      exact K.symm_apply_apply_slice t _
    rw [hsymm]
    exact hπ.map_liftDesc_eq hH' hgA hgc t ⟨u, hu⟩ hw hwu
  · intro h hh u hu
    obtain ⟨w, hw, hwu⟩ := hπ.surj (g u) (hgA hu)
    rw [hcov 1 u w hu hw hwu, hh w hw, hwu]

end Thurston.MS
