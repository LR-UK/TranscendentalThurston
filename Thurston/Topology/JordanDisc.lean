module

public import TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies
public import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint
public import TauCeti.Topology.FilledHull

@[expose] public section

/-! # A free plane homeomorphism moves a Jordan disc off itself (Epstein, Lemma 1.6, planar core)

Surface-topology layer (`docs/SURFACE-TOPOLOGY-PLAN.md`): the planar core of Epstein's
Lemma 1.6, the injectivity of the projection of a lifted Jordan disc.

**Theorem** (`disjoint_image_filledHull`). Let `C ⊆ ℂ` be a Jordan curve with closed Jordan disc
`D = filledHull C`, and let `g` be a homeomorphism of `ℂ` without fixed points. Suppose `g(C) = C`
or `g(C) ∩ C = ∅`, as for two lifts of a simple closed curve to a universal cover. Then
`g(D) ∩ D = ∅`.

In the application `ℂ` is the universal cover of the punctured surface, identified
homeomorphically with `ℍ` or the disc, and `g` is a nontrivial deck transformation.

**Proof.**
- If `g(C) = C`, then `g(D) = D` (`image_filledHull`), and Brouwer
  (`exists_fixedPoint_of_mapsTo_filledHull`, through Schoenflies) gives a fixed point.
- If `g(C)` meets `D`, it lies in `D` by connectedness, so `g(D) ⊆ D`, again giving a fixed point.
- Symmetrically for `g⁻¹` if `C` meets `g(D)`.
- Otherwise the connected `D` misses `g(C)`. If it met `g(D)` it would lie in `g(D)`, which would
  then contain `C`.

All tools are from Tau Ceti: Schoenflies, Brouwer, `filledHull`, and Jordan-curve connectedness.
-/

open Set Metric Bornology

noncomputable section

namespace Thurston

open TauCeti

/-- Filling a filled hull adds nothing. -/
theorem filledHull_filledHull {E : Type*} [TopologicalSpace E] [Bornology E] (K : Set E) :
    filledHull (filledHull K) = filledHull K := by
  refine Subset.antisymm (fun y hy => ?_) subset_filledHull
  by_contra hyK
  have hyK' : y ∉ K := fun h => hyK (subset_filledHull h)
  have hcomp : connectedComponentIn Kᶜ y ⊆ (filledHull K)ᶜ := fun z hz hzK => by
    have hzy := connectedComponentIn_eq hz
    have := (mem_filledHull_iff_of_mem_connectedComponentIn hz).1 hzK
    exact hyK (mem_filledHull_iff.2 (by rw [hzy]; exact (mem_filledHull_iff.1 hzK)))
  have hsub : connectedComponentIn Kᶜ y ⊆ connectedComponentIn (filledHull K)ᶜ y :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn (mem_compl hyK')) hcomp
  exact hyK (mem_filledHull_iff.2 ((mem_filledHull_iff.1 hy).subset hsub))

/-- Plane homeomorphisms carry filled hulls to filled hulls. -/
theorem image_filledHull (g : ℂ ≃ₜ ℂ) (K : Set ℂ) : g '' filledHull K = filledHull (g '' K) := by
  -- bounded sets go to bounded sets, both ways
  have hb : ∀ (h : ℂ ≃ₜ ℂ) (S : Set ℂ), IsBounded S → IsBounded (h '' S) := fun h S hS =>
    ((hS.isCompact_closure.image h.continuous).isBounded).subset
      (image_mono subset_closure)
  have hcomp : ∀ (h : ℂ ≃ₜ ℂ) (L : Set ℂ) (x : ℂ),
      h '' connectedComponentIn Lᶜ x = connectedComponentIn (h '' L)ᶜ (h x) := by
    intro h L x
    by_cases hx : x ∈ Lᶜ
    · rw [h.image_connectedComponentIn hx, h.image_compl]
    · have hx' : h x ∉ (h '' L)ᶜ := fun h' => hx fun hL => h' (mem_image_of_mem h hL)
      rw [connectedComponentIn_eq_empty hx, connectedComponentIn_eq_empty hx', image_empty]
  have key : ∀ (h : ℂ ≃ₜ ℂ) (L : Set ℂ), h '' filledHull L ⊆ filledHull (h '' L) := by
    rintro h L _ ⟨x, hx, rfl⟩
    rw [mem_filledHull_iff, ← hcomp]
    exact hb h _ (mem_filledHull_iff.1 hx)
  refine Subset.antisymm (key g K) ?_
  have h2 := key g.symm (g '' K)
  rw [← image_comp, Homeomorph.symm_comp_self, image_id] at h2
  intro y hy
  have : g.symm y ∈ filledHull K := h2 ⟨y, hy, rfl⟩
  exact ⟨g.symm y, this, g.apply_symm_apply y⟩

/-- Brouwer for a closed Jordan disc: a continuous self-map of `filledHull C` has a fixed point. -/
theorem exists_fixedPoint_of_mapsTo_filledHull {C : Set ℂ} (hC : IsJordanCurve C) {f : ℂ → ℂ}
    (hf : ContinuousOn f (filledHull C)) (hmaps : MapsTo f (filledHull C) (filledHull C)) :
    ∃ x ∈ filledHull C, f x = x := by
  obtain ⟨e, -, -, he⟩ := hC.exists_homeomorph_image_sphere
  -- conjugate to the closed unit disc
  have hin : ∀ z ∈ closedBall (0 : ℂ) 1, e z ∈ filledHull C := fun z hz => he ▸ mem_image_of_mem e hz
  have hout : ∀ z ∈ closedBall (0 : ℂ) 1, e.symm (f (e z)) ∈ closedBall (0 : ℂ) 1 := by
    intro z hz
    have : f (e z) ∈ e '' closedBall 0 1 := he ▸ hmaps (hin z hz)
    obtain ⟨w, hw, hwe⟩ := this
    rw [← hwe, e.symm_apply_apply]; exact hw
  let F : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1) :=
    ⟨fun z => ⟨e.symm (f (e z)), hout z z.2⟩, by
      refine Continuous.subtype_mk ?_ _
      refine e.symm.continuous.comp ?_
      exact hf.comp_continuous (e.continuous.comp continuous_subtype_val) fun z => hin z z.2⟩
  obtain ⟨y, hy⟩ := brouwerFixedPoint_closedBall (0 : ℂ) zero_le_one F
  refine ⟨e y, hin y y.2, ?_⟩
  have := congrArg Subtype.val hy
  simp only [F, ContinuousMap.coe_mk] at this
  calc f (e y) = e (e.symm (f (e y))) := (e.apply_symm_apply _).symm
    _ = e y := by rw [this]

/-- **Epstein, Lemma 1.6, planar core.** -/
theorem disjoint_image_filledHull {C : Set ℂ} (hC : IsJordanCurve C) (g : ℂ ≃ₜ ℂ)
    (hfree : ∀ x, g x ≠ x) (hgC : g '' C = C ∨ Disjoint (g '' C) C) :
    Disjoint (g '' filledHull C) (filledHull C) := by
  set D := filledHull C
  set C' := g '' C
  have hC' : IsJordanCurve C' := hC.image_homeomorph g
  have hD' : g '' D = filledHull C' := image_filledHull g C
  -- `g` cannot map `D` into itself, nor can `g⁻¹`
  have hno : ¬ (g '' D ⊆ D) := fun hsub => by
    obtain ⟨x, -, hx⟩ := exists_fixedPoint_of_mapsTo_filledHull hC g.continuous.continuousOn
      fun x hx => hsub (mem_image_of_mem g hx)
    exact hfree x hx
  have hno' : ¬ (D ⊆ g '' D) := fun hsub => by
    obtain ⟨x, -, hx⟩ := exists_fixedPoint_of_mapsTo_filledHull hC g.symm.continuous.continuousOn
      fun x hx => by
        obtain ⟨y, hy, hyx⟩ := hsub hx
        rw [← hyx, g.symm_apply_apply]; exact hy
    have hgx := congrArg g hx
    rw [g.apply_symm_apply] at hgx
    exact hfree x hgx.symm
  rcases hgC with heq | hdisj
  · exfalso; apply hno; rw [hD', show C' = C from heq]
  · rw [Set.disjoint_iff]
    rintro x ⟨hx1, hx2⟩
    by_cases hmeet : (C' ∩ D).Nonempty
    · -- `C'` lies in `D`, so `g(D) ⊆ D`
      have hsub : C' ⊆ D := hC'.isConnected.isPreconnected.subset_filledHull hdisj hmeet
      exact hno (hD' ▸ (filledHull_mono hsub).trans (filledHull_filledHull C).le)
    · by_cases hmeet' : (C ∩ g '' D).Nonempty
      · have hsub : C ⊆ g '' D := by
          rw [hD']
          exact hC.isConnected.isPreconnected.subset_filledHull hdisj.symm (by rwa [hD'] at hmeet')
        exact hno' ((filledHull_mono hsub).trans (by rw [hD', filledHull_filledHull]))
      · -- `D` misses `C'` and meets `g(D)`, so it lies in `g(D)`, which would contain `C`
        have hDconn : IsPreconnected D := by
          obtain ⟨e, -, -, he⟩ := hC.exists_homeomorph_image_sphere
          rw [show D = filledHull C from rfl, ← he]
          exact (convex_closedBall (0 : ℂ) 1).isPreconnected.image e e.continuous.continuousOn
        have hDC' : Disjoint D C' := by
          rw [Set.disjoint_iff]; rintro y ⟨hyD, hyC'⟩; exact hmeet ⟨y, hyC', hyD⟩
        have hsub : D ⊆ filledHull C' := hDconn.subset_filledHull hDC' ⟨x, hx2, hD' ▸ hx1⟩
        obtain ⟨c, hc⟩ := hC.nonempty
        exact hmeet' ⟨c, hc, hD' ▸ hsub (subset_filledHull hc)⟩


/-- **Epstein, Lemma 1.6 (covering form): the projection of a lifted Jordan disc is injective.**
Let `π : P → Y` have deck transformations acting transitively on fibres and freely (a deck map
with a fixed point is the identity), and let `h : P ≃ₜ ℂ` identify `P` with the plane. Let `C̃ ⊆ P`
be a closed lift of a simple closed curve: `h(C̃)` is a Jordan curve and `π` is injective on `C̃`.
Then `π` is injective on the lifted Jordan disc `h⁻¹(filledHull (h C̃))`. -/
theorem injOn_lifted_disc {P Y : Type*} [TopologicalSpace P] [TopologicalSpace Y] (π : P → Y)
    (h : P ≃ₜ ℂ)
    (deck : ∀ x y : P, π x = π y → ∃ g : P ≃ₜ P, (∀ z, π (g z) = π z) ∧ g x = y)
    (free : ∀ g : P ≃ₜ P, (∀ z, π (g z) = π z) → ∀ z, g z = z → ∀ w, g w = w)
    {Ct : Set P} (hJ : IsJordanCurve (h '' Ct)) (hinj : InjOn π Ct) :
    InjOn π (h ⁻¹' filledHull (h '' Ct)) := by
  intro x hx y hy hxy
  obtain ⟨g, hgπ, hgx⟩ := deck x y hxy
  by_contra hne
  -- `g` has no fixed point
  have hfree : ∀ z, g z ≠ z := fun z hz => hne (by rw [← hgx, free g hgπ z hz x])
  -- transport to the plane
  set G : ℂ ≃ₜ ℂ := (h.symm.trans g).trans h with hG
  have hGfree : ∀ w, G w ≠ w := fun w hw => by
    apply hfree (h.symm w)
    have := congrArg h.symm hw
    simpa [hG] using this
  -- `g(C̃)` misses `C̃`
  have hdisj : Disjoint (G '' (h '' Ct)) (h '' Ct) := by
    rw [Set.disjoint_iff]
    rintro w ⟨⟨_, ⟨a, ha, rfl⟩, hGa⟩, ⟨b, hb, hbw⟩⟩
    have hgab : g a = b := by
      apply h.injective
      rw [hbw, ← hGa]; simp [hG]
    have hab : a = b := hinj ha hb (by rw [← hgab, hgπ a])
    exact hfree a (by rw [hgab, hab])
  have hD := disjoint_image_filledHull hJ G hGfree (Or.inr hdisj)
  -- but `h y = G (h x)` lies in both
  have hyG : h y ∈ G '' filledHull (h '' Ct) := ⟨h x, hx, by simp [hG, hgx]⟩
  exact Set.disjoint_left.1 hD hyG hy

end Thurston
