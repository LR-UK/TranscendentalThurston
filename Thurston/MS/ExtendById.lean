module

public import TauCeti.Topology.Homotopy.Isotopy.Basic

@[expose] public section

/-! # Extension of an isotopy by the identity (topological core of McMullen–Sullivan 4.3)

Let `U` be an open subset of a space `X` and `Φ` an ambient isotopy of `U`. Extending each
`Φ_t` by the identity on `X ∖ U` gives a map `I × X → X`. It is continuous as soon as `Φ` moves
points near the frontier of `U` only a little, uniformly in time (`ShrinksAtFrontier`). If the
inverse isotopy has the same property, the extension is an ambient isotopy of `X`
(`AmbientIsotopy.extendById`).

In McMullen–Sullivan, Theorem 4.3, the hypothesis comes from hyperbolic geometry: a uniformly
quasiconformal isotopy relative to the ideal boundary moves points a bounded hyperbolic distance,
and hyperbolic balls of bounded radius shrink at the frontier. This file is the purely
topological part of that argument.
-/

open Set Filter Topology TauCeti unitInterval

namespace Thurston.MS

variable {X : Type*} [TopologicalSpace X] {U : Set X}

/-- A time-dependent self-map `k` of `U` *shrinks at the frontier* if, for every frontier point
`w` and neighbourhood `N` of `w`, all points of `U` close enough to `w` are mapped into `N` at
every time. -/
def ShrinksAtFrontier (U : Set X) (k : I × U → U) : Prop :=
  ∀ w ∈ frontier U, ∀ N ∈ 𝓝 w, ∃ N' ∈ 𝓝 w, ∀ (t : I) (x : U), (x : X) ∈ N' → (k (t, x) : X) ∈ N

open Classical in
/-- Extension of a time-dependent self-map of `U` by the identity on `X ∖ U`. -/
noncomputable def extendById (U : Set X) (k : I × U → U) (p : I × X) : X :=
  if h : p.2 ∈ U then (k (p.1, ⟨p.2, h⟩) : X) else p.2

omit [TopologicalSpace X] in
theorem extendById_of_mem (k : I × U → U) {t : I} {x : X} (hx : x ∈ U) :
    extendById U k (t, x) = k (t, ⟨x, hx⟩) := by
  simp [extendById, hx]

omit [TopologicalSpace X] in
theorem extendById_of_not_mem (k : I × U → U) {t : I} {x : X} (hx : x ∉ U) :
    extendById U k (t, x) = x := by
  simp [extendById, hx]

omit [TopologicalSpace X] in
theorem extendById_mem (k : I × U → U) {t : I} {x : X} (hx : x ∈ U) :
    extendById U k (t, x) ∈ U := by
  rw [extendById_of_mem k hx]
  exact (k _).2

/-- **Continuity of the extension by the identity.** -/
theorem continuous_extendById (hU : IsOpen U) {k : I × U → U} (hk : Continuous k)
    (hshrink : ShrinksAtFrontier U k) : Continuous (extendById U k) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t, x⟩
  by_cases hxU : x ∈ U
  · -- inside `U` the extension is `k`
    have hopen : IsOpen ((univ : Set I) ×ˢ U) := isOpen_univ.prod hU
    have hon : ContinuousOn (extendById U k) ((univ : Set I) ×ˢ U) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have : ((univ : Set I) ×ˢ U).domRestrict (extendById U k) =
          fun q => (k (q.1.1, ⟨q.1.2, q.2.2⟩) : X) := by
        funext q
        exact extendById_of_mem k q.2.2
      rw [this]
      fun_prop
    exact hon.continuousAt (hopen.mem_nhds ⟨mem_univ _, hxU⟩)
  · by_cases hxc : x ∈ closure U
    · -- a frontier point: use the shrinking hypothesis
      have hxf : x ∈ frontier U := ⟨hxc, by rwa [hU.interior_eq]⟩
      have hval : extendById U k (t, x) = x := extendById_of_not_mem k hxU
      show Tendsto _ _ (𝓝 (extendById U k (t, x)))
      rw [hval]
      intro N hN
      obtain ⟨N', hN', hmap⟩ := hshrink x hxf N hN
      have hprod : (univ : Set I) ×ˢ (N' ∩ N) ∈ 𝓝 (t, x) :=
        prod_mem_nhds univ_mem (inter_mem hN' hN)
      refine mem_map.2 ?_
      filter_upwards [hprod] with p hp
      show extendById U k p ∈ N
      obtain ⟨-, hp1, hp2⟩ := hp
      by_cases hpU : p.2 ∈ U
      · have : extendById U k p = k (p.1, ⟨p.2, hpU⟩) := extendById_of_mem k hpU
        rw [this]
        exact hmap p.1 ⟨p.2, hpU⟩ hp1
      · have : extendById U k p = p.2 := extendById_of_not_mem k hpU
        rw [this]
        exact hp2
    · -- away from the closure the extension is the projection
      have hev : extendById U k =ᶠ[𝓝 (t, x)] Prod.snd := by
        have : (univ : Set I) ×ˢ (closure U)ᶜ ∈ 𝓝 (t, x) :=
          prod_mem_nhds univ_mem (isClosed_closure.isOpen_compl.mem_nhds hxc)
        filter_upwards [this] with p hp
        exact extendById_of_not_mem k fun h => hp.2 (subset_closure h)
      exact continuousAt_snd.congr hev.symm

/-- The extensions of an ambient isotopy and of its inverse undo each other. -/
theorem extendById_symm_apply (Φ : AmbientIsotopy U) (t : I) (x : X) :
    extendById U (fun p => Φ.symm.toContinuousMap p)
      (t, extendById U (fun p => Φ.toContinuousMap p) (t, x)) = x := by
  by_cases hx : x ∈ U
  · rw [extendById_of_mem _ hx, extendById_of_mem _ (Φ.toContinuousMap (t, ⟨x, hx⟩)).2]
    simp only [Subtype.coe_eta, AmbientIsotopy.symm_apply_apply_slice]
  · rw [extendById_of_not_mem _ hx, extendById_of_not_mem _ hx]

/-- The extensions of the inverse of an ambient isotopy and of the isotopy undo each other. -/
theorem extendById_apply_symm (Φ : AmbientIsotopy U) (t : I) (x : X) :
    extendById U (fun p => Φ.toContinuousMap p)
      (t, extendById U (fun p => Φ.symm.toContinuousMap p) (t, x)) = x := by
  by_cases hx : x ∈ U
  · rw [extendById_of_mem _ hx, extendById_of_mem _ (Φ.symm.toContinuousMap (t, ⟨x, hx⟩)).2]
    simp only [Subtype.coe_eta, AmbientIsotopy.apply_symm_apply_slice]
  · rw [extendById_of_not_mem _ hx, extendById_of_not_mem _ hx]

/-- **Extension of an ambient isotopy by the identity.** If an ambient isotopy of an open set
`U` and its inverse both shrink at the frontier of `U`, their extensions by the identity form an
ambient isotopy of `X`. -/
noncomputable def _root_.TauCeti.AmbientIsotopy.extendById (hU : IsOpen U) (Φ : AmbientIsotopy U)
    (hΦ : ShrinksAtFrontier U fun p => Φ.toContinuousMap p)
    (hΦs : ShrinksAtFrontier U fun p => Φ.symm.toContinuousMap p) : AmbientIsotopy X where
  toFun := Thurston.MS.extendById U fun p => Φ.toContinuousMap p
  continuous_toFun := continuous_extendById hU Φ.toContinuousMap.continuous hΦ
  isHomeomorph_total' := by
    let e : (I × X) ≃ₜ (I × X) :=
      { toFun := fun p => (p.1, Thurston.MS.extendById U (fun p => Φ.toContinuousMap p) p)
        invFun := fun p => (p.1, Thurston.MS.extendById U (fun p => Φ.symm.toContinuousMap p) p)
        left_inv := fun p => by
          obtain ⟨t, x⟩ := p
          simp only [extendById_symm_apply Φ t x]
        right_inv := fun p => by
          obtain ⟨t, x⟩ := p
          simp only [extendById_apply_symm Φ t x]
        continuous_toFun := continuous_fst.prodMk
          (continuous_extendById hU Φ.toContinuousMap.continuous hΦ)
        continuous_invFun := continuous_fst.prodMk
          (continuous_extendById hU Φ.symm.toContinuousMap.continuous hΦs) }
    exact e.isHomeomorph
  map_zero_left' x := by
    by_cases hx : x ∈ U
    · rw [extendById_of_mem _ hx]
      simp only [AmbientIsotopy.map_zero_left]
    · exact extendById_of_not_mem _ hx

namespace ExtendById

variable (hU : IsOpen U) (Φ : AmbientIsotopy U)
  (hΦ : ShrinksAtFrontier U fun p => Φ.toContinuousMap p)
  (hΦs : ShrinksAtFrontier U fun p => Φ.symm.toContinuousMap p)

theorem apply_of_mem (t : I) {x : X} (hx : x ∈ U) :
    (Φ.extendById hU hΦ hΦs).toContinuousMap (t, x) = Φ.toContinuousMap (t, ⟨x, hx⟩) :=
  extendById_of_mem _ hx

theorem apply_of_not_mem (t : I) {x : X} (hx : x ∉ U) :
    (Φ.extendById hU hΦ hΦs).toContinuousMap (t, x) = x :=
  extendById_of_not_mem _ hx

end ExtendById

end Thurston.MS
