module

public import Thurston.Topology.DiscLift
public import Thurston.Foliation.Basic
public import TauCeti.Geometry.Manifold.LocallyContractible
public import TauCeti.Topology.Algebra.Module.LocallyContractible

@[expose] public section

/-! # Discs bounded by inessential and peripheral simple loops (stage-1 capping)

Let `X` be a Riemann surface and `A ⊆ X` a closed set of marks.

* `exists_disc_of_not_essential`: a simple loop in `X ∖ A` that is not essential (null-homotopic
  in `X ∖ A`) bounds an embedded closed disc in `X ∖ A` (Theorem 1.7). This needs a disc cover of
  `X ∖ A`.
* `exists_disc_of_peripheral`: an essential simple loop that is peripheral at a mark `a` (it can be
  freely homotoped into every neighbourhood of `a`) bounds an embedded closed disc whose only mark
  is `a`, lying in the open disc. This needs a disc cover of `X ∖ (A ∖ {a})`.

**Proof of the peripheral case.** Charted spaces are strongly locally contractible (Tau Ceti), so
`a` has a contractible neighbourhood `s` avoiding `A ∖ {a}`. Homotoping the loop into `s` shows it
is null-homotopic in `X ∖ (A ∖ {a})`, and Theorem 1.7 there gives an embedded disc `Φ`. If `Φ`
missed `a`, the loop would factor through the (contractible) closed disc inside `X ∖ A`,
contradicting essentiality. The boundary is the loop, so `a` lies in the open disc.

In both cases the boundary is parametrised pointwise, `Φ (g t) = γ t` with `|g t| = 1`, and the
open disc is open in `X` (invariance of domain). Lifting through a branched cover is the content
of `Thurston/Topology/DiscLift.lean` (unbranched case) and `peripheral_component_dichotomy`.
-/

open Set Metric Topology

noncomputable section

namespace Thurston

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- **Capping an inessential simple loop.** -/
theorem exists_disc_of_not_essential {A : Set X} {π : ℂ → X} (hπ : MS.IsHoloDiscCover A π)
    (γ : C(Circle, (Aᶜ : Set X))) (hs : IsSimpleLoop γ) (hne : ¬ IsEssentialLoop γ) :
    ∃ Φ : ℂ → X, Continuous Φ ∧ InjOn Φ (closedBall 0 1) ∧
      Φ '' sphere 0 1 = range (fun t => (γ t : X)) ∧ MapsTo Φ (closedBall 0 1) Aᶜ ∧
      IsOpen (Φ '' ball 0 1) ∧
      ∃ g : C(Circle, ℂ), (∀ t, g t ∈ sphere (0 : ℂ) 1) ∧ ∀ t, Φ (g t) = γ t := by
  have hnull : γ.Nullhomotopic := by
    by_contra h
    exact hne fun y hy => h ⟨y, hy⟩
  exact hπ.exists_embedded_disc γ hnull hs

/-- A peripheral loop becomes null-homotopic after forgetting the
mark about which it is peripheral. -/
theorem nullhomotopic_after_forgetting_peripheral_mark
    {A : Set X} {a : X} (hA : IsClosed (A \ {a}))
    (γ : C(Circle, (Aᶜ : Set X)))
    (hper : ∀ U ∈ 𝓝 a, ∃ γ' : C(Circle, (Aᶜ : Set X)),
      γ'.Homotopic γ ∧ ∀ t, (γ' t : X) ∈ U) :
    ((ContinuousMap.inclusion (compl_subset_compl.2
      (sdiff_subset : A \ {a} ⊆ A))).comp γ).Nullhomotopic := by
  have := ChartedSpace.stronglyLocallyContractibleSpace ℂ X
  have hsub : (Aᶜ : Set X) ⊆ (A \ {a})ᶜ := compl_subset_compl.2 sdiff_subset
  let ι : C((Aᶜ : Set X), ((A \ {a})ᶜ : Set X)) := ⟨Set.inclusion hsub, continuous_inclusion hsub⟩
  -- a contractible neighbourhood of `a` avoiding the other marks
  obtain ⟨s, ⟨hsn, hsc, hsU⟩⟩ :=
    (contractible_subset_basis hA.isOpen_compl (fun h => h.2 rfl)).ex_mem
  obtain ⟨γ', hγ'h, hγ's⟩ := hper s hsn
  -- the loop is null-homotopic in `X ∖ (A ∖ {a})`
  have hnull : (ι.comp γ).Nullhomotopic := by
    let δ : C(Circle, s) := ⟨fun t => ⟨γ' t, hγ's t⟩, by fun_prop⟩
    let j : C(s, ((A \ {a})ᶜ : Set X)) := ⟨fun x => ⟨x, hsU x.2⟩, by fun_prop⟩
    have h1 : (j.comp δ).Nullhomotopic := by
      simpa using ((id_nullhomotopic s).comp_left δ).comp_right j
    have h2 : (ι.comp γ').Homotopic (ι.comp γ) := (ContinuousMap.Homotopic.refl ι).comp hγ'h
    have h3 : ι.comp γ' = j.comp δ := by ext; rfl
    obtain ⟨y, hy⟩ := h1
    exact ⟨y, h2.symm.trans (h3 ▸ hy)⟩
  exact hnull

/-- **Capping a peripheral simple loop.** -/
theorem exists_disc_of_peripheral {A : Set X} {a : X} (ha : a ∈ A) (hA : IsClosed (A \ {a}))
    {π : ℂ → X} (hπ : MS.IsHoloDiscCover (A \ {a}) π)
    (γ : C(Circle, (Aᶜ : Set X))) (hs : IsSimpleLoop γ) (hess : IsEssentialLoop γ)
    (hper : ∀ U ∈ 𝓝 a, ∃ γ' : C(Circle, (Aᶜ : Set X)), γ'.Homotopic γ ∧ ∀ t, (γ' t : X) ∈ U) :
    ∃ Φ : ℂ → X, Continuous Φ ∧ InjOn Φ (closedBall 0 1) ∧
      Φ '' sphere 0 1 = range (fun t => (γ t : X)) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, Φ z ∈ A → Φ z = a) ∧ a ∈ Φ '' ball 0 1 ∧
      IsOpen (Φ '' ball 0 1) ∧
      ∃ g : C(Circle, ℂ), (∀ t, g t ∈ sphere (0 : ℂ) 1) ∧ ∀ t, Φ (g t) = γ t := by
  have hsub : (Aᶜ : Set X) ⊆ (A \ {a})ᶜ := compl_subset_compl.2 sdiff_subset
  let ι : C((Aᶜ : Set X), ((A \ {a})ᶜ : Set X)) := ⟨Set.inclusion hsub, continuous_inclusion hsub⟩
  have hnull : (ι.comp γ).Nullhomotopic :=
    nullhomotopic_after_forgetting_peripheral_mark hA γ hper
  have hinj : Function.Injective (ι.comp γ) := fun s t h =>
    hs (Set.inclusion_injective hsub h)
  obtain ⟨Φ, hΦc, hΦi, hΦs, hΦA, hΦo, g, hg1, hg⟩ := hπ.exists_embedded_disc _ hnull hinj
  have hrange : range (fun t => ((ι.comp γ) t : X)) = range (fun t => (γ t : X)) := rfl
  rw [hrange] at hΦs
  -- the only possible mark on the disc is `a`
  have honly : ∀ z ∈ closedBall (0 : ℂ) 1, Φ z ∈ A → Φ z = a := fun z hz hzA => by
    by_contra h
    exact hΦA hz ⟨hzA, h⟩
  -- `a` lies on the disc, otherwise the loop is inessential in `X ∖ A`
  have hacl : a ∈ Φ '' closedBall 0 1 := by
    by_contra hna
    have hmaps : ∀ z ∈ closedBall (0 : ℂ) 1, Φ z ∈ (Aᶜ : Set X) := fun z hz hzA =>
      hna ⟨z, hz, honly z hz hzA⟩
    let Φ' : C(ClosedDisc, (Aᶜ : Set X)) :=
      ⟨fun z => ⟨Φ z, hmaps z z.2⟩, by fun_prop⟩
    let g' : C(Circle, ClosedDisc) :=
      ⟨fun t => ⟨g t, sphere_subset_closedBall (hg1 t)⟩, by fun_prop⟩
    have heq : Φ'.comp g' = γ := by
      ext t
      exact hg t
    have hn : (Φ'.comp g').Nullhomotopic := by
      simpa using ((id_nullhomotopic ClosedDisc).comp_left g').comp_right Φ'
    rw [heq] at hn
    obtain ⟨y, hy⟩ := hn
    exact hess y hy
  have haball : a ∈ Φ '' ball 0 1 := by
    obtain ⟨z, hz, hza⟩ := hacl
    refine ⟨z, ?_, hza⟩
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
    · exact mem_ball_zero_iff.2 h
    · exfalso
      have : a ∈ Φ '' sphere 0 1 := ⟨z, mem_sphere_zero_iff_norm.2 h, hza⟩
      rw [hΦs] at this
      obtain ⟨t, ht⟩ := this
      exact (γ t).2 (by rw [show (γ t : X) = a from ht]; exact ha)
  exact ⟨Φ, hΦc, hΦi, hΦs, honly, haball, hΦo, g, hg1, hg⟩

/-- **A loop bounding an unmarked disc is inessential.** -/
theorem not_essential_of_disc {A : Set X} (γ : C(Circle, (Aᶜ : Set X))) {Φ : ℂ → X}
    (hΦc : Continuous Φ) (hΦA : MapsTo Φ (closedBall 0 1) Aᶜ) (g : C(Circle, ℂ))
    (hg1 : ∀ t, g t ∈ sphere (0 : ℂ) 1) (hg : ∀ t, Φ (g t) = γ t) : ¬ IsEssentialLoop γ := by
  intro hess
  let Φ' : C(ClosedDisc, (Aᶜ : Set X)) := ⟨fun z => ⟨Φ z, hΦA z.2⟩, by fun_prop⟩
  let g' : C(Circle, ClosedDisc) :=
    ⟨fun t => ⟨g t, sphere_subset_closedBall (hg1 t)⟩, by fun_prop⟩
  have heq : Φ'.comp g' = γ := by
    ext t
    exact hg t
  have hn : (Φ'.comp g').Nullhomotopic := by
    simpa using ((id_nullhomotopic ClosedDisc).comp_left g').comp_right Φ'
  rw [heq] at hn
  obtain ⟨y, hy⟩ := hn
  exact hess y hy

/-- **A loop bounding a disc with one interior mark is peripheral.** If `γ = Φ ∘ g` on the
boundary of an embedded disc `Φ` whose only mark is `a = Φ z₀` with `|z₀| < 1`, then `γ` can be
freely homotoped into every neighbourhood of `a` (shrink radially towards `z₀`). -/
theorem peripheral_of_disc {A : Set X} {a : X} (γ : C(Circle, (Aᶜ : Set X))) {Φ : ℂ → X}
    (hΦc : Continuous Φ) (hΦi : InjOn Φ (closedBall 0 1))
    (honly : ∀ z ∈ closedBall (0 : ℂ) 1, Φ z ∈ A → Φ z = a) {z₀ : ℂ} (hz₀ : ‖z₀‖ < 1)
    (ha : Φ z₀ = a) (g : C(Circle, ℂ)) (hg1 : ∀ t, g t ∈ sphere (0 : ℂ) 1)
    (hg : ∀ t, Φ (g t) = γ t) :
    ∀ U ∈ 𝓝 a, ∃ γ' : C(Circle, (Aᶜ : Set X)), γ'.Homotopic γ ∧ ∀ t, (γ' t : X) ∈ U := by
  intro U hU
  have hU' : Φ ⁻¹' U ∈ 𝓝 z₀ := hΦc.continuousAt.preimage_mem_nhds (ha ▸ hU)
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU'
  set r : ℝ := min (ε / 4) 1 with hr
  have hr0 : 0 < r := lt_min (by positivity) one_pos
  have hr1 : r ≤ 1 := min_le_right _ _
  -- the shrinking map `w ↦ z₀ + c (w - z₀)` for `c ∈ [r, 1]`
  let P : ℝ → Circle → ℂ := fun c t => z₀ + c * (g t - z₀)
  have hPmem : ∀ c ∈ Icc r 1, ∀ t, P c t ∈ closedBall (0 : ℂ) 1 := fun c hc t => by
    have hconv := convex_closedBall (0 : ℂ) 1
    have h1 : z₀ ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz₀.le
    have h2 : g t ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall (hg1 t)
    have := hconv h1 h2 (sub_nonneg.2 hc.2) (hr0.le.trans hc.1) (by ring)
    have heq : P c t = ((1 - c : ℝ) : ℂ) * z₀ + (c : ℂ) * g t := by
      simp only [P]; push_cast; ring
    rw [heq]
    simpa [Complex.real_smul] using this
  have hPne : ∀ c ∈ Icc r 1, ∀ t, P c t ≠ z₀ := fun c hc t h => by
    have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast (hr0.trans_le hc.1).ne'
    have : (c : ℂ) * (g t - z₀) = 0 := by simpa [P] using h
    rcases mul_eq_zero.1 this with h' | h'
    · exact hc0 h'
    · have := mem_sphere_zero_iff_norm.1 (hg1 t)
      rw [sub_eq_zero.1 h'] at this
      exact hz₀.ne this
  have hPA : ∀ c ∈ Icc r 1, ∀ t, Φ (P c t) ∈ (Aᶜ : Set X) := fun c hc t hA => by
    have := honly _ (hPmem c hc t) hA
    exact hPne c hc t (hΦi (hPmem c hc t) (mem_closedBall_zero_iff.2 hz₀.le) (this.trans ha.symm))
  have hPc : Continuous fun p : ℝ × Circle => P p.1 p.2 := by fun_prop
  -- the homotopy from the shrunken loop to `γ`, through `c = r + s (1 - r)`
  let c : unitInterval → ℝ := fun s => r + s * (1 - r)
  have hc : ∀ s, c s ∈ Icc r 1 := fun s => ⟨by
      have := mul_nonneg s.2.1 (sub_nonneg.2 hr1); simp only [c]; linarith, by
      have := mul_le_of_le_one_left (sub_nonneg.2 hr1) s.2.2; simp only [c]; linarith⟩
  let H : C(unitInterval × Circle, (Aᶜ : Set X)) :=
    ⟨fun p => ⟨Φ (P (c p.1) p.2), hPA _ (hc p.1) p.2⟩, by
      refine Continuous.subtype_mk ?_ _
      exact hΦc.comp (hPc.comp (by fun_prop : Continuous fun p : unitInterval × Circle =>
        (c p.1, p.2)))⟩
  let γ' : C(Circle, (Aᶜ : Set X)) := ⟨fun t => H (0, t), by fun_prop⟩
  have h1 : ∀ t, H (1, t) = γ t := fun t => Subtype.ext (by
    show Φ (P (c 1) t) = γ t
    have : P (c 1) t = g t := by simp [P, c]
    rw [this, hg])
  let F : γ'.Homotopy γ :=
    { toContinuousMap := H
      map_zero_left := fun t => rfl
      map_one_left := h1 }
  refine ⟨γ', Nonempty.intro F, fun t => hεU ?_⟩
  · show P (c 0) t ∈ ball z₀ ε
    rw [mem_ball, dist_eq_norm]
    have hgz : ‖g t - z₀‖ ≤ 2 := by
      calc ‖g t - z₀‖ ≤ ‖g t‖ + ‖z₀‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add (mem_sphere_zero_iff_norm.1 (hg1 t)).le hz₀.le
        _ = 2 := by norm_num
    have hre : P (c 0) t - z₀ = (r : ℂ) * (g t - z₀) := by simp [P, c]
    rw [hre, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    calc r * ‖g t - z₀‖ ≤ (ε / 4) * 2 :=
          mul_le_mul (min_le_left _ _) hgz (norm_nonneg _) (by positivity)
      _ < ε := by linarith

end Thurston
