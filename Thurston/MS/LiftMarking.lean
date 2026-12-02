module

public import Thurston.MS.HoloDiscCover
public import Thurston.Teichmuller.Isotopy
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section

/-! # Lifting a marking isotopy to the unit disc

Let `π` be a holomorphic covering of `X ∖ A` by the unit disc `Δ` (`IsHoloDiscCover A π`) and let
`Φ` be an ambient isotopy of `X` fixing `A` pointwise. Restricted to `X ∖ A`, `Φ_t ∘ π` is a
homotopy into `X ∖ A`; by the homotopy lifting property of the covering it lifts to a homotopy
`Φ̃_t` of `Δ` starting at the identity (`liftIso`, `liftAt`).

* `map_liftAt`: `π ∘ Φ̃_t = Φ_t ∘ π` on `Δ`;
* `liftAt_symm_liftAt`, `liftAt_liftAt_symm`: the lift of `Φ⁻¹` is a two-sided inverse at every
  time, so every `Φ̃_t` is a homeomorphism of `Δ`;
* `liftAt_deck`: every `Φ̃_t` commutes with every deck transformation `γ` (`IsDiskAutPlus γ`,
  `π ∘ γ = π` on `Δ`): `Φ̃_t ∘ γ` and `γ ∘ Φ̃_t` both lift `Φ_t ∘ π ∘ γ = Φ_t ∘ π` and agree at
  `t = 0`, so they agree by uniqueness of homotopy lifts.

`exists_lift_of_isotopicToIdRel` packages these for `F = Φ̃_1` when `h = Φ_1`.
-/

open Set Metric Filter Topology Complex TauCeti unitInterval

noncomputable section

namespace Thurston.MS

namespace IsHoloDiscCover

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {A : Set X} {π : ℂ → X}

/-- `π` on the disc, as a map out of the subtype `Δ`. -/
def discMap (π : ℂ → X) : ball (0 : ℂ) 1 → X := fun w => π w

/-- The total space of the covering of `X ∖ A`: the points of `Δ` over `X ∖ A` (all of `Δ`). -/
abbrev Tot (π : ℂ → X) (A : Set X) : Set (ball (0 : ℂ) 1) := discMap π ⁻¹' Aᶜ

theorem norm_tot_lt (e : Tot π A) : ‖((e : ball (0 : ℂ) 1) : ℂ)‖ < 1 :=
  mem_ball_zero_iff.1 (e : ball (0 : ℂ) 1).2

variable (hπ : IsHoloDiscCover A π)
include hπ

/-- A point of `Δ` as a point of the total space. -/
def toTot (w : ℂ) (hw : ‖w‖ < 1) : Tot π A :=
  ⟨⟨w, mem_ball_zero_iff.2 hw⟩, hπ.not_mem w hw⟩

@[simp] theorem coe_toTot (w : ℂ) (hw : ‖w‖ < 1) :
    (((hπ.toTot w hw : Tot π A) : ball (0 : ℂ) 1) : ℂ) = w := rfl

theorem toTot_coe (e : Tot π A) (h : ‖((e : ball (0 : ℂ) 1) : ℂ)‖ < 1) :
    hπ.toTot ((e : ball (0 : ℂ) 1) : ℂ) h = e := rfl

theorem isCoveringMap_tot : IsCoveringMap ((Aᶜ).restrictPreimage (discMap π)) :=
  hπ.isCoveringMapOn.isCoveringMap_restrictPreimage

theorem continuous_discMap : Continuous (discMap π) :=
  continuousOn_iff_continuous_domRestrict.1 hπ.continuousOn_ball

theorem continuous_coe_tot : Continuous fun e : Tot π A => ((e : ball (0 : ℂ) 1) : ℂ) :=
  continuous_subtype_val.comp continuous_subtype_val

section Lift

variable {Φ : AmbientIsotopy X} (hΦA : ∀ t : I, ∀ a ∈ A, Φ.toContinuousMap (t, a) = a)

/-- The homotopy `Φ_t ∘ π` on the total space, with values in `X ∖ A`. -/
def isoAlong : C(I × Tot π A, (Aᶜ : Set X)) :=
  ⟨fun p => ⟨Φ.toContinuousMap (p.1, π ((p.2 : ball (0 : ℂ) 1) : ℂ)),
      apply_not_mem_of_fixes hΦA p.1 p.2.2⟩,
    (Φ.toContinuousMap.continuous.comp (continuous_fst.prodMk
      (hπ.continuous_discMap.comp (continuous_subtype_val.comp continuous_snd)))).subtype_mk _⟩

theorem isoAlong_zero (e : Tot π A) :
    isoAlong hπ hΦA (0, e) = (Aᶜ).restrictPreimage (discMap π) (ContinuousMap.id _ e) :=
  Subtype.ext (Φ.map_zero_left _)

/-- **The lift of the isotopy** `Φ_t ∘ π` to the total space, starting at the identity. -/
def liftIso : C(I × Tot π A, Tot π A) :=
  hπ.isCoveringMap_tot.liftHomotopy (isoAlong hπ hΦA) (ContinuousMap.id _) (isoAlong_zero hπ hΦA)

theorem liftIso_zero (e : Tot π A) : liftIso hπ hΦA (0, e) = e :=
  hπ.isCoveringMap_tot.liftHomotopy_zero _ _ _ e

theorem map_liftIso (t : I) (e : Tot π A) :
    π ((liftIso hπ hΦA (t, e) : ball (0 : ℂ) 1) : ℂ) =
      Φ.toContinuousMap (t, π ((e : ball (0 : ℂ) 1) : ℂ)) :=
  congrArg Subtype.val
    (congrFun (hπ.isCoveringMap_tot.liftHomotopy_lifts _ _ (isoAlong_zero hπ hΦA)) (t, e))

/-- Two lifts covering mutually inverse isotopies compose to the identity. -/
theorem liftIso_comp_eq_self {Ψ : AmbientIsotopy X}
    (hΨA : ∀ t : I, ∀ a ∈ A, Ψ.toContinuousMap (t, a) = a)
    (hinv : ∀ (t : I) (y : X), Ψ.toContinuousMap (t, Φ.toContinuousMap (t, y)) = y)
    (t : I) (e : Tot π A) :
    liftIso hπ hΨA (t, liftIso hπ hΦA (t, e)) = e := by
  set L := liftIso hπ hΦA
  set M := liftIso hπ hΨA
  let g : I → Tot π A := fun s => M (s, L (s, e))
  have hg : Continuous g :=
    M.continuous.comp (continuous_id.prodMk (L.continuous.comp (continuous_id.prodMk
      continuous_const)))
  have hp : ∀ s, (Aᶜ).restrictPreimage (discMap π) (g s) =
      (Aᶜ).restrictPreimage (discMap π) e := by
    intro s
    apply Subtype.ext
    change π ((M (s, L (s, e)) : ball (0 : ℂ) 1) : ℂ) = π ((e : ball (0 : ℂ) 1) : ℂ)
    rw [map_liftIso hπ hΨA, map_liftIso hπ hΦA, hinv]
  have hconst := hπ.isCoveringMap_tot.const_of_comp hg
    (fun s s' => (hp s).trans (hp s').symm) t 0
  change g t = e
  rw [hconst]
  change M (0, L (0, e)) = e
  rw [liftIso_zero, liftIso_zero]

/-- A deck transformation, as a self-map of the total space. -/
def deckTot {γ : ℂ → ℂ} (hγ : IsDiskAutPlus γ) : C(Tot π A, Tot π A) :=
  ⟨fun e => hπ.toTot (γ ((e : ball (0 : ℂ) 1) : ℂ))
      (isDiskAutPlus_mapsTo_disk γ hγ _ (norm_tot_lt e)), by
    have hγc : ContinuousOn γ (ball 0 1) := fun z hz =>
      (isDiskAutPlus_differentiableAt γ hγ z
        (mem_ball_zero_iff.1 hz)).continuousAt.continuousWithinAt
    have hc : Continuous fun e : Tot π A => γ ((e : ball (0 : ℂ) 1) : ℂ) :=
      hγc.comp_continuous hπ.continuous_coe_tot fun e => (e : ball (0 : ℂ) 1).2
    exact (hc.subtype_mk _).subtype_mk _⟩

/-- **The lift commutes with deck transformations**, at every time. -/
theorem liftIso_deck {γ : ℂ → ℂ} (hγ : IsDiskAutPlus γ)
    (hγπ : ∀ w : ℂ, ‖w‖ < 1 → π (γ w) = π w) (t : I) (e : Tot π A) :
    liftIso hπ hΦA (t, deckTot hπ hγ e) = deckTot hπ hγ (liftIso hπ hΦA (t, e)) := by
  set L := liftIso hπ hΦA
  set g := deckTot hπ hγ
  have H0 : ∀ e, (isoAlong hπ hΦA).comp (ContinuousMap.prodMap (ContinuousMap.id I) g) (0, e) =
      (Aᶜ).restrictPreimage (discMap π) (g e) := fun e => Subtype.ext (Φ.map_zero_left _)
  have h1 : (fun p : I × Tot π A => L (p.1, g p.2)) =
      hπ.isCoveringMap_tot.liftHomotopy _ g H0 := by
    rw [hπ.isCoveringMap_tot.eq_liftHomotopy_iff]
    refine ⟨fun e => by fun_prop, ?_, fun e => liftIso_zero hπ hΦA _⟩
    funext p
    apply Subtype.ext
    exact map_liftIso hπ hΦA p.1 (g p.2)
  have h2 : (fun p : I × Tot π A => g (L p)) = hπ.isCoveringMap_tot.liftHomotopy _ g H0 := by
    rw [hπ.isCoveringMap_tot.eq_liftHomotopy_iff]
    refine ⟨fun e => by fun_prop, ?_, fun e => ?_⟩
    · funext p
      apply Subtype.ext
      change π (γ ((L p : ball (0 : ℂ) 1) : ℂ)) =
        Φ.toContinuousMap (p.1, π (γ ((p.2 : ball (0 : ℂ) 1) : ℂ)))
      rw [hγπ _ (norm_tot_lt _), hγπ _ (norm_tot_lt _)]
      exact map_liftIso hπ hΦA p.1 p.2
    · show g (L (0, e)) = g e
      rw [liftIso_zero]
  exact congrFun (h1.trans h2.symm) (t, e)

/-- The time-`t` lift `Φ̃_t` as a map `ℂ → ℂ` (the identity off `Δ`). -/
def liftAt (t : I) (w : ℂ) : ℂ :=
  if hw : ‖w‖ < 1 then ((liftIso hπ hΦA (t, hπ.toTot w hw) : ball (0 : ℂ) 1) : ℂ) else w

theorem liftAt_eq (t : I) {w : ℂ} (hw : ‖w‖ < 1) :
    liftAt hπ hΦA t w = ((liftIso hπ hΦA (t, hπ.toTot w hw) : ball (0 : ℂ) 1) : ℂ) :=
  dif_pos hw

theorem norm_liftAt_lt (t : I) {w : ℂ} (hw : ‖w‖ < 1) : ‖liftAt hπ hΦA t w‖ < 1 := by
  rw [liftAt_eq hπ hΦA t hw]
  exact norm_tot_lt _

/-- `π ∘ Φ̃_t = Φ_t ∘ π` on `Δ`. -/
theorem map_liftAt (t : I) {w : ℂ} (hw : ‖w‖ < 1) :
    π (liftAt hπ hΦA t w) = Φ.toContinuousMap (t, π w) := by
  rw [liftAt_eq hπ hΦA t hw]
  exact map_liftIso hπ hΦA t _

theorem liftAt_zero {w : ℂ} (hw : ‖w‖ < 1) : liftAt hπ hΦA 0 w = w := by
  rw [liftAt_eq hπ hΦA 0 hw, liftIso_zero]
  rfl

theorem continuousOn_liftAt (t : I) : ContinuousOn (liftAt hπ hΦA t) (ball 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have : (ball (0 : ℂ) 1).domRestrict (liftAt hπ hΦA t) = fun w : ball (0 : ℂ) 1 =>
      ((liftIso hπ hΦA (t, (⟨w, hπ.not_mem w (mem_ball_zero_iff.1 w.2)⟩ : Tot π A)) :
        ball (0 : ℂ) 1) : ℂ) := by
    funext w
    exact liftAt_eq hπ hΦA t (mem_ball_zero_iff.1 w.2)
  rw [this]
  exact continuous_subtype_val.comp (continuous_subtype_val.comp ((liftIso hπ hΦA).continuous.comp
    (continuous_const.prodMk (continuous_id.subtype_mk _))))

/-- The lift of `Φ⁻¹` is a left inverse of the lift of `Φ`, at every time. -/
theorem liftAt_symm_liftAt (t : I) {w : ℂ} (hw : ‖w‖ < 1) :
    liftAt hπ (symm_fixes hΦA) t (liftAt hπ hΦA t w) = w := by
  rw [liftAt_eq hπ (symm_fixes hΦA) t (norm_liftAt_lt hπ hΦA t hw)]
  have h := liftIso_comp_eq_self hπ hΦA (symm_fixes hΦA)
    (fun t y => Φ.symm_apply_apply_slice t y) t (hπ.toTot w hw)
  have he : hπ.toTot (liftAt hπ hΦA t w) (norm_liftAt_lt hπ hΦA t hw) =
      liftIso hπ hΦA (t, hπ.toTot w hw) := by
    apply Subtype.ext; apply Subtype.ext
    exact liftAt_eq hπ hΦA t hw
  rw [he, h]
  rfl

/-- The lift of `Φ⁻¹` is a right inverse of the lift of `Φ`, at every time. -/
theorem liftAt_liftAt_symm (t : I) {w : ℂ} (hw : ‖w‖ < 1) :
    liftAt hπ hΦA t (liftAt hπ (symm_fixes hΦA) t w) = w := by
  rw [liftAt_eq hπ hΦA t (norm_liftAt_lt hπ (symm_fixes hΦA) t hw)]
  have h := liftIso_comp_eq_self hπ (symm_fixes hΦA) hΦA
    (fun t y => Φ.apply_symm_apply_slice t y) t (hπ.toTot w hw)
  have he : hπ.toTot (liftAt hπ (symm_fixes hΦA) t w) (norm_liftAt_lt hπ (symm_fixes hΦA) t hw) =
      liftIso hπ (symm_fixes hΦA) (t, hπ.toTot w hw) := by
    apply Subtype.ext; apply Subtype.ext
    exact liftAt_eq hπ (symm_fixes hΦA) t hw
  rw [he, h]
  rfl

/-- **`Φ̃_t` commutes with every deck transformation.** -/
theorem liftAt_deck {γ : ℂ → ℂ} (hγ : IsDiskAutPlus γ)
    (hγπ : ∀ w : ℂ, ‖w‖ < 1 → π (γ w) = π w) (t : I) {w : ℂ} (hw : ‖w‖ < 1) :
    liftAt hπ hΦA t (γ w) = γ (liftAt hπ hΦA t w) := by
  rw [liftAt_eq hπ hΦA t (isDiskAutPlus_mapsTo_disk γ hγ w hw), liftAt_eq hπ hΦA t hw]
  have h := liftIso_deck hπ hΦA hγ hγπ t (hπ.toTot w hw)
  exact congrArg (fun e : Tot π A => ((e : ball (0 : ℂ) 1) : ℂ)) h

end Lift

end IsHoloDiscCover

open IsHoloDiscCover in
/-- **T1: the lift of a marking isotopic to the identity rel `A`.** If `h` is isotopic to the
identity relative to `A`, there are maps `F, G : ℂ → ℂ` that are mutually inverse homeomorphisms
of `Δ`, with `π ∘ F = h ∘ π` on `Δ`, and with `F` commuting with every deck transformation of
`π`. (`F` is the time-`1` lift of the isotopy, `G` the time-`1` lift of the inverse isotopy.) -/
theorem exists_lift_of_isotopicToIdRel {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {A : Set X} {π : ℂ → X} (hπ : IsHoloDiscCover A π) {h : X ≃ₜ X}
    (hiso : IsotopicToIdRel A h) :
    ∃ F G : ℂ → ℂ, ContinuousOn F (ball 0 1) ∧ ContinuousOn G (ball 0 1) ∧
      (∀ w : ℂ, ‖w‖ < 1 → ‖F w‖ < 1) ∧ (∀ w : ℂ, ‖w‖ < 1 → ‖G w‖ < 1) ∧
      (∀ w : ℂ, ‖w‖ < 1 → G (F w) = w) ∧ (∀ w : ℂ, ‖w‖ < 1 → F (G w) = w) ∧
      (∀ w : ℂ, ‖w‖ < 1 → π (F w) = h (π w)) ∧
      (∀ γ : ℂ → ℂ, IsDiskAutPlus γ → (∀ w : ℂ, ‖w‖ < 1 → π (γ w) = π w) →
        ∀ w : ℂ, ‖w‖ < 1 → F (γ w) = γ (F w)) := by
  obtain ⟨Φ, hΦA, hΦ⟩ := hiso
  refine ⟨liftAt hπ hΦA 1, liftAt hπ (symm_fixes hΦA) 1, continuousOn_liftAt hπ hΦA 1,
    continuousOn_liftAt hπ (symm_fixes hΦA) 1, fun w hw => norm_liftAt_lt hπ hΦA 1 hw,
    fun w hw => norm_liftAt_lt hπ (symm_fixes hΦA) 1 hw,
    fun w hw => liftAt_symm_liftAt hπ hΦA 1 hw, fun w hw => liftAt_liftAt_symm hπ hΦA 1 hw,
    fun w hw => ?_, fun γ hγ hγπ w hw => liftAt_deck hπ hΦA hγ hγπ 1 hw⟩
  rw [map_liftAt hπ hΦA 1 hw, ← hΦ, AmbientIsotopy.final_apply]

end Thurston.MS
