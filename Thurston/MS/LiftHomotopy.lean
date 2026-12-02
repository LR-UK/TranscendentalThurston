module

public import Thurston.MS.LiftMarking

@[expose] public section

/-! # Lifting a homeomorphism homotopic to the identity on `X ∖ A`

`HasDeckLift π h` packages what the McMullen–Sullivan assembly (T2–T5, D2) uses about the change
of marking `h`. It asks for a lift `F` of `h` to the disc cover `π` of `X ∖ A` (`π ∘ F = h ∘ π`)
with a two-sided continuous inverse on `Δ`, commuting with every deck transformation.

* `hasDeckLift_of_isotopicToIdRel`: the earlier route, from an isotopy rel `A`.
* `hasDeckLift_of_homotopic`: from a **homotopy** `H : I × (X ∖ A) → X ∖ A` between the identity
  and `h`. `F` is the endpoint of the lifted homotopy. It commutes with deck transformations by
  uniqueness of homotopy lifts.

  The inverse needs no homotopy. Take any lift `G'` of `h⁻¹ ∘ π`. Then `G' ∘ F` covers `π`, and is
  corrected by a lift `E` of `π` with `E (G' (F 0)) = 0`. With `G = E ∘ G'`, uniqueness of lifts
  gives `G ∘ F = id` and `F ∘ G = id` on `Δ`.

This is the input for "homotopic on `X ∖ A` ⇒ isotopic relative to `A`" (Baer–Epstein,
quasiconformal form; `docs/BRIDGE-PLAN.md`, step 1).
-/

open Set Metric Filter Topology Complex TauCeti unitInterval

noncomputable section

namespace Thurston.MS

/-- A deck-equivariant lift of `h` with a two-sided inverse on the disc. -/
def HasDeckLift {X : Type*} (π : ℂ → X) (h : X → X) : Prop :=
  ∃ F G : ℂ → ℂ, ContinuousOn F (ball 0 1) ∧ ContinuousOn G (ball 0 1) ∧
    (∀ w : ℂ, ‖w‖ < 1 → ‖F w‖ < 1) ∧ (∀ w : ℂ, ‖w‖ < 1 → ‖G w‖ < 1) ∧
    (∀ w : ℂ, ‖w‖ < 1 → G (F w) = w) ∧ (∀ w : ℂ, ‖w‖ < 1 → F (G w) = w) ∧
    (∀ w : ℂ, ‖w‖ < 1 → π (F w) = h (π w)) ∧
    (∀ γ : ℂ → ℂ, IsDiskAutPlus γ → (∀ w : ℂ, ‖w‖ < 1 → π (γ w) = π w) →
      ∀ w : ℂ, ‖w‖ < 1 → F (γ w) = γ (F w))

theorem hasDeckLift_of_isotopicToIdRel {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {A : Set X} {π : ℂ → X} (hπ : IsHoloDiscCover A π) {h : X ≃ₜ X}
    (hiso : IsotopicToIdRel A h) : HasDeckLift π h :=
  exists_lift_of_isotopicToIdRel hπ hiso

namespace IsHoloDiscCover

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {A : Set X} {π : ℂ → X}
  (hπ : IsHoloDiscCover A π)
include hπ

section Hom

variable {H : C(I × (Aᶜ : Set X), (Aᶜ : Set X))} (hH0 : ∀ x, H (0, x) = x)

/-- The homotopy `H_t ∘ π` on the total space. -/
def homAlong : C(I × Tot π A, (Aᶜ : Set X)) :=
  ⟨fun p => H (p.1, (Aᶜ).restrictPreimage (discMap π) p.2),
    H.continuous.comp (continuous_fst.prodMk
      (hπ.continuous_discMap.restrictPreimage.comp continuous_snd))⟩

include hH0 in
theorem homAlong_zero (e : Tot π A) :
    homAlong hπ (H := H) (0, e) = (Aᶜ).restrictPreimage (discMap π) (ContinuousMap.id _ e) :=
  hH0 _

/-- **The lift of the homotopy**, starting at the identity. -/
def liftHom : C(I × Tot π A, Tot π A) :=
  hπ.isCoveringMap_tot.liftHomotopy (homAlong hπ (H := H)) (ContinuousMap.id _)
    (homAlong_zero hπ hH0)

theorem liftHom_zero (e : Tot π A) : liftHom hπ hH0 (0, e) = e :=
  hπ.isCoveringMap_tot.liftHomotopy_zero _ _ _ e

theorem map_liftHom (t : I) (e : Tot π A) :
    π ((liftHom hπ hH0 (t, e) : ball (0 : ℂ) 1) : ℂ) =
      (H (t, (Aᶜ).restrictPreimage (discMap π) e) : X) :=
  congrArg Subtype.val
    (congrFun (hπ.isCoveringMap_tot.liftHomotopy_lifts _ _ (homAlong_zero hπ hH0)) (t, e))

/-- **The lifted homotopy commutes with deck transformations.** -/
theorem liftHom_deck {γ : ℂ → ℂ} (hγ : IsDiskAutPlus γ)
    (hγπ : ∀ w : ℂ, ‖w‖ < 1 → π (γ w) = π w) (t : I) (e : Tot π A) :
    liftHom hπ hH0 (t, deckTot hπ hγ e) = deckTot hπ hγ (liftHom hπ hH0 (t, e)) := by
  set L := liftHom hπ hH0
  set g := deckTot hπ hγ
  have hg : ∀ e, (Aᶜ).restrictPreimage (discMap π) (g e) =
      (Aᶜ).restrictPreimage (discMap π) e := fun e =>
    Subtype.ext (hγπ _ (norm_tot_lt e))
  have H0 : ∀ e, (homAlong hπ (H := H)).comp
      (ContinuousMap.prodMap (ContinuousMap.id I) g) (0, e) =
      (Aᶜ).restrictPreimage (discMap π) (g e) := fun e => hH0 _
  have h1 : (fun p : I × Tot π A => L (p.1, g p.2)) =
      hπ.isCoveringMap_tot.liftHomotopy _ g H0 := by
    rw [hπ.isCoveringMap_tot.eq_liftHomotopy_iff]
    refine ⟨fun e => by fun_prop, ?_, fun e => liftHom_zero hπ hH0 _⟩
    funext p
    apply Subtype.ext
    exact map_liftHom hπ hH0 p.1 (g p.2)
  have h2 : (fun p : I × Tot π A => g (L p)) = hπ.isCoveringMap_tot.liftHomotopy _ g H0 := by
    rw [hπ.isCoveringMap_tot.eq_liftHomotopy_iff]
    refine ⟨fun e => by fun_prop, ?_, fun e => ?_⟩
    · funext p
      apply Subtype.ext
      change π (γ ((L p : ball (0 : ℂ) 1) : ℂ)) =
        (H (p.1, (Aᶜ).restrictPreimage (discMap π) (g p.2)) : X)
      rw [hγπ _ (norm_tot_lt _), hg]
      exact map_liftHom hπ hH0 p.1 p.2
    · show g (L (0, e)) = g e
      rw [liftHom_zero]
  exact congrFun (h1.trans h2.symm) (t, e)

/-- The endpoint of the lifted homotopy, as a map `ℂ → ℂ`. -/
def liftHomEnd (w : ℂ) : ℂ :=
  if hw : ‖w‖ < 1 then ((liftHom hπ hH0 (1, hπ.toTot w hw) : ball (0 : ℂ) 1) : ℂ) else w

theorem liftHomEnd_eq {w : ℂ} (hw : ‖w‖ < 1) :
    liftHomEnd hπ hH0 w = ((liftHom hπ hH0 (1, hπ.toTot w hw) : ball (0 : ℂ) 1) : ℂ) :=
  dif_pos hw

theorem norm_liftHomEnd_lt {w : ℂ} (hw : ‖w‖ < 1) : ‖liftHomEnd hπ hH0 w‖ < 1 := by
  rw [liftHomEnd_eq hπ hH0 hw]
  exact norm_tot_lt _

theorem continuousOn_liftHomEnd : ContinuousOn (liftHomEnd hπ hH0) (ball 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have : (ball (0 : ℂ) 1).domRestrict (liftHomEnd hπ hH0) = fun w : ball (0 : ℂ) 1 =>
      ((liftHom hπ hH0 (1, (⟨w, hπ.not_mem w (mem_ball_zero_iff.1 w.2)⟩ : Tot π A)) :
        ball (0 : ℂ) 1) : ℂ) := by
    funext w
    exact liftHomEnd_eq hπ hH0 (mem_ball_zero_iff.1 w.2)
  rw [this]
  exact continuous_subtype_val.comp (continuous_subtype_val.comp
    ((liftHom hπ hH0).continuous.comp (continuous_const.prodMk (continuous_id.subtype_mk _))))

theorem map_liftHomEnd {w : ℂ} (hw : ‖w‖ < 1) :
    π (liftHomEnd hπ hH0 w) = (H (1, ⟨π w, hπ.not_mem w hw⟩) : X) := by
  rw [liftHomEnd_eq hπ hH0 hw]
  exact map_liftHom hπ hH0 1 _

theorem liftHomEnd_deck {γ : ℂ → ℂ} (hγ : IsDiskAutPlus γ)
    (hγπ : ∀ w : ℂ, ‖w‖ < 1 → π (γ w) = π w) {w : ℂ} (hw : ‖w‖ < 1) :
    liftHomEnd hπ hH0 (γ w) = γ (liftHomEnd hπ hH0 w) := by
  have hγw := isDiskAutPlus_mapsTo_disk γ hγ w hw
  rw [liftHomEnd_eq hπ hH0 hγw, liftHomEnd_eq hπ hH0 hw]
  have h := liftHom_deck hπ hH0 hγ hγπ 1 (hπ.toTot w hw)
  exact congrArg (fun e : Tot π A => ((e : ball (0 : ℂ) 1) : ℂ)) h

end Hom

end IsHoloDiscCover

/-- **A homeomorphism homotopic to the identity on `X ∖ A` has a deck-equivariant lift.** -/
theorem hasDeckLift_of_homotopic {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {A : Set X} {π : ℂ → X} (hπ : IsHoloDiscCover A π) {h : X ≃ₜ X}
    (hsA : ∀ x, x ∉ A → h.symm x ∉ A) {H : C(I × (Aᶜ : Set X), (Aᶜ : Set X))}
    (hH0 : ∀ x, H (0, x) = x) (hH1 : ∀ x, (H (1, x) : X) = h x) : HasDeckLift π h := by
  set F := hπ.liftHomEnd hH0 with hFdef
  have hFc : ContinuousOn F (ball 0 1) := hπ.continuousOn_liftHomEnd hH0
  have hFΔ : ∀ w : ℂ, ‖w‖ < 1 → ‖F w‖ < 1 := fun w hw => hπ.norm_liftHomEnd_lt hH0 hw
  have hFπ : ∀ w : ℂ, ‖w‖ < 1 → π (F w) = h (π w) := fun w hw => by
    rw [hπ.map_liftHomEnd hH0 hw, hH1]
  have hmF : MapsTo F (ball 0 1) (ball 0 1) := fun w hw =>
    mem_ball_zero_iff.2 (hFΔ w (mem_ball_zero_iff.1 hw))
  -- a lift `G'` of `h⁻¹ ∘ π`
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hn0 : ‖(0 : ℂ)‖ < 1 := by simp
  obtain ⟨e₀, he₀, he₀π⟩ := hπ.surj (h.symm (π 0)) (hsA _ (hπ.not_mem 0 hn0))
  obtain ⟨G', hG'c, hG', -⟩ := hπ.exists_lift isOpen_ball (convex_ball 0 1)
    (f := fun z => h.symm (π z)) (h.symm.continuous.comp_continuousOn hπ.continuousOn_ball)
    (fun z hz => hsA _ (hπ.not_mem z (mem_ball_zero_iff.1 hz))) h0 he₀ he₀π
  have hmG' : MapsTo G' (ball 0 1) (ball 0 1) := fun z hz => mem_ball_zero_iff.2 (hG' z hz).1
  -- the correction `E`
  set D := fun z => G' (F z) with hD
  have hD0 : D 0 ∈ ball (0 : ℂ) 1 := hmG' (hmF h0)
  have hDπ : π (D 0) = π 0 := by
    simp only [hD, (hG' _ (hmF h0)).2, hFπ 0 hn0, Homeomorph.symm_apply_apply]
  obtain ⟨E, hEc, hE, hE0⟩ := hπ.exists_lift isOpen_ball (convex_ball 0 1) (f := π)
    hπ.continuousOn_ball (fun z hz => hπ.not_mem z (mem_ball_zero_iff.1 hz)) hD0 hn0 hDπ.symm
  have hmE : MapsTo E (ball 0 1) (ball 0 1) := fun z hz => mem_ball_zero_iff.2 (hE z hz).1
  set G := fun z => E (G' z) with hG
  have hGc : ContinuousOn G (ball 0 1) := hEc.comp hG'c hmG'
  have hGΔ : ∀ w : ℂ, ‖w‖ < 1 → ‖G w‖ < 1 := fun w hw =>
    (hE _ (hmG' (mem_ball_zero_iff.2 hw))).1
  have hGπ : ∀ z ∈ ball (0 : ℂ) 1, π (G z) = h.symm (π z) := fun z hz => by
    simp only [hG, (hE _ (hmG' hz)).2, (hG' z hz).2]
  -- `G ∘ F = id`
  have hGF : EqOn (fun z => G (F z)) id (ball 0 1) := by
    refine hπ.eqOn_of_lift isOpen_ball (convex_ball 0 1) (hGc.comp hFc hmF) continuousOn_id
      (fun z hz => hGΔ _ (hFΔ z (mem_ball_zero_iff.1 hz))) (fun z hz => mem_ball_zero_iff.1 hz)
      (fun z hz => ?_) h0 ?_
    · rw [hGπ _ (hmF hz), hFπ z (mem_ball_zero_iff.1 hz), Homeomorph.symm_apply_apply]
      rfl
    · exact hE0
  -- `F ∘ G = id`
  have hF0 : F 0 ∈ ball (0 : ℂ) 1 := hmF h0
  have hFG : EqOn (fun z => F (G z)) id (ball 0 1) := by
    have hmG : MapsTo G (ball 0 1) (ball 0 1) := fun z hz =>
      mem_ball_zero_iff.2 (hGΔ z (mem_ball_zero_iff.1 hz))
    refine hπ.eqOn_of_lift isOpen_ball (convex_ball 0 1) (hFc.comp hGc hmG) continuousOn_id
      (fun z hz => hFΔ _ (hGΔ z (mem_ball_zero_iff.1 hz))) (fun z hz => mem_ball_zero_iff.1 hz)
      (fun z hz => ?_) hF0 ?_
    · rw [hFπ _ (hGΔ z (mem_ball_zero_iff.1 hz)), hGπ z hz, Homeomorph.apply_symm_apply]
      rfl
    · show F (G (F 0)) = F 0
      rw [show G (F 0) = 0 from hGF h0]
  exact ⟨F, G, hFc, hGc, hFΔ, hGΔ, fun w hw => hGF (mem_ball_zero_iff.2 hw),
    fun w hw => hFG (mem_ball_zero_iff.2 hw), hFπ,
    fun γ hγ hγπ w hw => hπ.liftHomEnd_deck hH0 hγ hγπ hw⟩

end Thurston.MS
