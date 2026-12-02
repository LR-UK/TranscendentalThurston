module

public import Thurston.MS.LiftMarking
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section

/-! # Descending an equivariant isotopy of the disc and lifting it through a covering (T3)

Let `π` be a holomorphic covering of `X ∖ A` by the unit disc (`IsHoloDiscCover A π`) and let
`G : I → ℂ → ℂ` be a time-dependent self-map of the disc that is jointly continuous, starts at the
identity and commutes with every deck transformation of `π` (`IsDeckEquivIsotopy π G`).

* **Descent** (`descend`). `g_t (π w) = π (G_t w)` is well defined (`exists_deck`) and jointly
  continuous on `I × (X ∖ A)`: `id × π` is an open quotient map (`IsCoveringMap.isOpenMap`).
* **Lift through a covering** (`liftDesc`). Let `g|U : U → X ∖ A` be a covering map. The homotopy
  `(t, u) ↦ g_t (g u)` lifts, starting at the identity, to `k : C(I × U, U)` with
  `g ∘ k_t = g_t ∘ g` (`map_liftDesc`). Lifts of mutually inverse isotopies are inverse
  (`liftDesc_comp_eq_self`), so we obtain an ambient isotopy of `U` (`descIso`).
* **Tracks** (`liftDesc_eq_track`). If `ρ : Δ → U` lifts `π` through `g|U` with `ρ w = u`
  (it exists: `exists_track`), then `k_t u = ρ (G_t w)`.
-/

open Set Metric Filter Topology Complex TauCeti unitInterval

noncomputable section

namespace Thurston.MS

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {A : Set X} {π : ℂ → X}

/-- A time-dependent self-map of the disc which is jointly continuous, preserves the disc, starts
at the identity and commutes with every deck transformation of `π`. -/
structure IsDeckEquivIsotopy (π : ℂ → X) (G : I → ℂ → ℂ) : Prop where
  cont : ContinuousOn (fun p : I × ℂ => G p.1 p.2) (univ ×ˢ ball 0 1)
  norm_lt : ∀ t z, ‖z‖ < 1 → ‖G t z‖ < 1
  zero : ∀ z, ‖z‖ < 1 → G 0 z = z
  deck : ∀ γ : ℂ → ℂ, IsDiskAutPlus γ → (∀ w : ℂ, ‖w‖ < 1 → π (γ w) = π w) →
    ∀ t z, ‖z‖ < 1 → G t (γ z) = γ (G t z)

namespace IsDeckEquivIsotopy

variable {G : I → ℂ → ℂ} (hG : IsDeckEquivIsotopy π G)
include hG

omit [TopologicalSpace X] [ChartedSpace ℂ X] in
theorem continuous_apply {w : ℂ} (hw : ‖w‖ < 1) : Continuous fun t : I => G t w :=
  hG.cont.comp_continuous (continuous_id.prodMk continuous_const)
    fun _ => ⟨mem_univ _, mem_ball_zero_iff.2 hw⟩

end IsDeckEquivIsotopy

namespace IsHoloDiscCover

open IsDeckEquivIsotopy

variable (hπ : IsHoloDiscCover A π) {G : I → ℂ → ℂ} (hG : IsDeckEquivIsotopy π G)

include hπ hG in
/-- The descended map is well defined. -/
theorem map_eq_of_map_eq (t : I) {w w' : ℂ} (hw : ‖w‖ < 1) (hw' : ‖w'‖ < 1) (h : π w = π w') :
    π (G t w) = π (G t w') := by
  obtain ⟨γ, hγ, hγw, hγπ⟩ := hπ.exists_deck hw hw' h
  rw [← hγw, hG.deck γ hγ hγπ t w hw, hγπ _ (hG.norm_lt t w hw)]

/-- The descended map `(t, π w) ↦ π (G_t w)`, with values in `X`. -/
def descendFun (G : I → ℂ → ℂ) (p : I × (Aᶜ : Set X)) : X :=
  π (G p.1 (hπ.surj p.2 p.2.2).choose)

include hG in
theorem descendFun_eq (t : I) (x : (Aᶜ : Set X)) {w : ℂ} (hw : ‖w‖ < 1) (hwx : π w = x) :
    hπ.descendFun G (t, x) = π (G t w) :=
  hπ.map_eq_of_map_eq hG t (hπ.surj x x.2).choose_spec.1 hw
    ((hπ.surj x x.2).choose_spec.2.trans hwx.symm)

include hG in
theorem descendFun_not_mem (p : I × (Aᶜ : Set X)) : hπ.descendFun G p ∉ A :=
  hπ.not_mem _ (hG.norm_lt _ _ (hπ.surj p.2 p.2.2).choose_spec.1)

include hπ in
/-- The covering `Δ → X ∖ A` is an open quotient map. -/
theorem isOpenQuotientMap_tot : IsOpenQuotientMap ((Aᶜ).restrictPreimage (discMap π)) where
  surjective x := by
    obtain ⟨w, hw, hwx⟩ := hπ.surj x x.2
    exact ⟨hπ.toTot w hw, Subtype.ext hwx⟩
  continuous := hπ.isCoveringMap_tot.continuous
  isOpenMap := hπ.isCoveringMap_tot.isOpenMap

include hG in
theorem continuous_descendFun : Continuous (hπ.descendFun G) := by
  have hpq := (IsOpenQuotientMap.id (X := I)).prodMap (hπ.isOpenQuotientMap_tot (A := A))
  rw [← hpq.continuous_comp_iff]
  have heq : hπ.descendFun G ∘ Prod.map (id : I → I) ((Aᶜ).restrictPreimage (discMap π)) =
      fun p : I × Tot π A => π (G p.1 ((p.2 : ball (0 : ℂ) 1) : ℂ)) :=
    funext fun p => hπ.descendFun_eq hG _ _ (norm_tot_lt p.2) rfl
  rw [heq]
  have hc : Continuous fun p : I × Tot π A => G p.1 ((p.2 : ball (0 : ℂ) 1) : ℂ) :=
    hG.cont.comp_continuous (continuous_fst.prodMk (hπ.continuous_coe_tot.comp continuous_snd))
      fun p => ⟨mem_univ _, (p.2 : ball (0 : ℂ) 1).2⟩
  exact hπ.continuousOn_ball.comp_continuous hc
    fun p => mem_ball_zero_iff.2 (hG.norm_lt _ _ (norm_tot_lt p.2))

/-- **T3 (a): the descended isotopy** `g_t (π w) = π (G_t w)` of `X ∖ A`. -/
def descend : C(I × (Aᶜ : Set X), (Aᶜ : Set X)) :=
  ⟨fun p => ⟨hπ.descendFun G p, hπ.descendFun_not_mem hG p⟩,
    (hπ.continuous_descendFun hG).subtype_mk _⟩

theorem descend_eq (t : I) (x : (Aᶜ : Set X)) {w : ℂ} (hw : ‖w‖ < 1) (hwx : π w = x) :
    (hπ.descend hG (t, x) : X) = π (G t w) :=
  hπ.descendFun_eq hG t x hw hwx

theorem descend_zero (x : (Aᶜ : Set X)) : hπ.descend hG (0, x) = x := by
  obtain ⟨w, hw, hwx⟩ := hπ.surj x x.2
  apply Subtype.ext
  rw [hπ.descend_eq hG 0 x hw hwx, hG.zero w hw, hwx]

/-- Descents of mutually inverse equivariant isotopies are inverse. -/
theorem descend_comp {G' : I → ℂ → ℂ} (hG' : IsDeckEquivIsotopy π G')
    (hinv : ∀ t z, ‖z‖ < 1 → G' t (G t z) = z) (t : I) (x : (Aᶜ : Set X)) :
    hπ.descend hG' (t, hπ.descend hG (t, x)) = x := by
  obtain ⟨w, hw, hwx⟩ := hπ.surj x x.2
  apply Subtype.ext
  rw [hπ.descend_eq hG' t _ (hG.norm_lt t w hw) (hπ.descend_eq hG t x hw hwx).symm,
    hinv t w hw, hwx]

section Lift

variable {Y : Type*} [TopologicalSpace Y] {U : Set Y} {g : Y → X} (hgA : MapsTo g U Aᶜ)
  (hgc : IsCoveringMap (MapsTo.restrict g U Aᶜ hgA))

/-- The homotopy `(t, u) ↦ g_t (g u)` of `U` into `X ∖ A`. -/
def descAlong : C(I × U, (Aᶜ : Set X)) :=
  ⟨fun p => hπ.descend hG (p.1, MapsTo.restrict g U Aᶜ hgA p.2),
    (hπ.descend hG).continuous.comp (continuous_fst.prodMk (hgc.continuous.comp continuous_snd))⟩

theorem descAlong_zero (u : U) :
    hπ.descAlong hG hgA hgc (0, u) = MapsTo.restrict g U Aᶜ hgA (ContinuousMap.id _ u) :=
  hπ.descend_zero hG _

/-- **T3 (b): the lift of the descended isotopy** through the covering `g|U`, starting at the
identity. -/
def liftDesc : C(I × U, U) :=
  hgc.liftHomotopy (hπ.descAlong hG hgA hgc) (ContinuousMap.id _) (hπ.descAlong_zero hG hgA hgc)

theorem liftDesc_zero (u : U) : hπ.liftDesc hG hgA hgc (0, u) = u :=
  hgc.liftHomotopy_zero _ _ _ u

theorem map_liftDesc (t : I) (u : U) :
    MapsTo.restrict g U Aᶜ hgA (hπ.liftDesc hG hgA hgc (t, u)) =
      hπ.descend hG (t, MapsTo.restrict g U Aᶜ hgA u) :=
  congrFun (hgc.liftHomotopy_lifts _ _ (hπ.descAlong_zero hG hgA hgc)) (t, u)

/-- `g ∘ k_t = g_t ∘ g`, read through any point `w` of the disc over `g u`. -/
theorem map_liftDesc_eq (t : I) (u : U) {w : ℂ} (hw : ‖w‖ < 1) (hwu : π w = g u) :
    g (hπ.liftDesc hG hgA hgc (t, u)) = π (G t w) :=
  (congrArg Subtype.val (hπ.map_liftDesc hG hgA hgc t u)).trans
    (hπ.descend_eq hG t _ hw hwu)

/-- Lifts of mutually inverse equivariant isotopies compose to the identity. -/
theorem liftDesc_comp_eq_self {G' : I → ℂ → ℂ} (hG' : IsDeckEquivIsotopy π G')
    (hinv : ∀ t z, ‖z‖ < 1 → G' t (G t z) = z) (t : I) (u : U) :
    hπ.liftDesc hG' hgA hgc (t, hπ.liftDesc hG hgA hgc (t, u)) = u := by
  set L := hπ.liftDesc hG hgA hgc
  set M := hπ.liftDesc hG' hgA hgc
  let c : I → U := fun s => M (s, L (s, u))
  have hc : Continuous c :=
    M.continuous.comp (continuous_id.prodMk (L.continuous.comp (continuous_id.prodMk
      continuous_const)))
  have hp : ∀ s, MapsTo.restrict g U Aᶜ hgA (c s) = MapsTo.restrict g U Aᶜ hgA u := by
    intro s
    change MapsTo.restrict g U Aᶜ hgA (M (s, L (s, u))) = _
    rw [hπ.map_liftDesc hG' hgA hgc, hπ.map_liftDesc hG hgA hgc, hπ.descend_comp hG hG' hinv]
  have hconst := hgc.const_of_comp hc (fun s s' => (hp s).trans (hp s').symm) t 0
  change c t = u
  rw [hconst]
  change M (0, L (0, u)) = u
  rw [liftDesc_zero, liftDesc_zero]

/-- **T3 (b): the lifted isotopy as an ambient isotopy of `U`.** Its inverse is the lift of the
inverse isotopy (`descIso_symm_apply`). -/
def descIso {G' : I → ℂ → ℂ} (hG' : IsDeckEquivIsotopy π G')
    (hinv : ∀ t z, ‖z‖ < 1 → G' t (G t z) = z) (hinv' : ∀ t z, ‖z‖ < 1 → G t (G' t z) = z) :
    AmbientIsotopy U where
  toContinuousMap := hπ.liftDesc hG hgA hgc
  isHomeomorph_total' := by
    let e : (I × U) ≃ₜ (I × U) :=
      { toFun := fun p => (p.1, hπ.liftDesc hG hgA hgc p)
        invFun := fun p => (p.1, hπ.liftDesc hG' hgA hgc p)
        left_inv := fun p => by
          obtain ⟨t, u⟩ := p
          simp only [hπ.liftDesc_comp_eq_self hG hgA hgc hG' hinv t u]
        right_inv := fun p => by
          obtain ⟨t, u⟩ := p
          simp only [hπ.liftDesc_comp_eq_self hG' hgA hgc hG hinv' t u]
        continuous_toFun := continuous_fst.prodMk (hπ.liftDesc hG hgA hgc).continuous
        continuous_invFun := continuous_fst.prodMk (hπ.liftDesc hG' hgA hgc).continuous }
    exact e.isHomeomorph
  map_zero_left' := hπ.liftDesc_zero hG hgA hgc

theorem descIso_apply {G' : I → ℂ → ℂ} (hG' : IsDeckEquivIsotopy π G')
    (hinv : ∀ t z, ‖z‖ < 1 → G' t (G t z) = z) (hinv' : ∀ t z, ‖z‖ < 1 → G t (G' t z) = z)
    (p : I × U) :
    (hπ.descIso hG hgA hgc hG' hinv hinv').toContinuousMap p = hπ.liftDesc hG hgA hgc p := rfl

theorem descIso_symm_apply {G' : I → ℂ → ℂ} (hG' : IsDeckEquivIsotopy π G')
    (hinv : ∀ t z, ‖z‖ < 1 → G' t (G t z) = z) (hinv' : ∀ t z, ‖z‖ < 1 → G t (G' t z) = z)
    (p : I × U) :
    (hπ.descIso hG hgA hgc hG' hinv hinv').symm.toContinuousMap p =
      hπ.liftDesc hG' hgA hgc p := by
  obtain ⟨t, u⟩ := p
  set Φ := hπ.descIso hG hgA hgc hG' hinv hinv'
  have h : Φ.toContinuousMap (t, hπ.liftDesc hG' hgA hgc (t, u)) = u :=
    hπ.liftDesc_comp_eq_self hG' hgA hgc hG hinv' t u
  conv_lhs => rw [← h]
  exact Φ.symm_apply_apply_slice t _

include hπ hgc in
/-- **Lifts of `π` through `g|U`.** The disc is simply connected, so `π` lifts through the
covering `g|U` with any prescribed value over a point of the disc. -/
theorem exists_track (u : U) {w : ℂ} (hw : ‖w‖ < 1) (hwu : π w = g u) :
    ∃ ρ : C(ball (0 : ℂ) 1, U), ρ ⟨w, mem_ball_zero_iff.2 hw⟩ = u ∧ ∀ z, g (ρ z) = π z := by
  have := (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, mem_ball_self one_pos⟩
  have := (isOpen_ball (x := (0 : ℂ)) (ε := 1)).locallyPathConnectedSpace
  let f : C(ball (0 : ℂ) 1, (Aᶜ : Set X)) :=
    ⟨fun z => ⟨π z, hπ.not_mem z (mem_ball_zero_iff.1 z.2)⟩,
      hπ.continuous_discMap.subtype_mk _⟩
  obtain ⟨ρ, ⟨hρw, hρg⟩, -⟩ := hgc.existsUnique_continuousMap_lifts f
    ⟨w, mem_ball_zero_iff.2 hw⟩ u (Subtype.ext hwu.symm)
  exact ⟨ρ, hρw, fun z => congrArg Subtype.val (congrFun hρg z)⟩

/-- **T3 (c): disc-bounded tracks.** If `ρ` lifts `π` through `g|U` and `ρ w = u`, then
`k_t u = ρ (G_t w)`. -/
theorem liftDesc_eq_track (t : I) (u : U) {w : ℂ} (hw : ‖w‖ < 1) (ρ : C(ball (0 : ℂ) 1, U))
    (hρw : ρ ⟨w, mem_ball_zero_iff.2 hw⟩ = u) (hρg : ∀ z, g (ρ z) = π z) :
    hπ.liftDesc hG hgA hgc (t, u) = ρ ⟨G t w, mem_ball_zero_iff.2 (hG.norm_lt t w hw)⟩ := by
  have hwu : π w = g u := by rw [← hρw, hρg]
  have h1 : Continuous fun s : I => hπ.liftDesc hG hgA hgc (s, u) :=
    (hπ.liftDesc hG hgA hgc).continuous.comp (continuous_id.prodMk continuous_const)
  have h2 : Continuous fun s : I => ρ ⟨G s w, mem_ball_zero_iff.2 (hG.norm_lt s w hw)⟩ :=
    ρ.continuous.comp ((hG.continuous_apply hw).subtype_mk _)
  have he : MapsTo.restrict g U Aᶜ hgA ∘ (fun s : I => hπ.liftDesc hG hgA hgc (s, u)) =
      MapsTo.restrict g U Aᶜ hgA ∘
        (fun s : I => ρ ⟨G s w, mem_ball_zero_iff.2 (hG.norm_lt s w hw)⟩) := by
    funext s
    apply Subtype.ext
    change g (hπ.liftDesc hG hgA hgc (s, u)) = g (ρ _)
    rw [hπ.map_liftDesc_eq hG hgA hgc s u hw hwu, hρg]
  have h0 : hπ.liftDesc hG hgA hgc (0, u) =
      ρ ⟨G 0 w, mem_ball_zero_iff.2 (hG.norm_lt 0 w hw)⟩ := by
    rw [hπ.liftDesc_zero, ← hρw]
    congr 1
    exact Subtype.ext (hG.zero w hw).symm
  exact congrFun (hgc.eq_of_comp_eq h1 h2 he 0 h0) t

end Lift

end IsHoloDiscCover

end Thurston.MS
