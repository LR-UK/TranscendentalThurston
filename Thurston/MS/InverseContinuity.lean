module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Compactness.Compact

@[expose] public section

/-! # Continuity of inverses and joint continuity of families

General-topology helpers for the Earle–McMullen isotopy.

* `continuousOn_invFunOn_of_isCompact'`: the inverse of a continuous injective self-map of a
  compact subset `S` of a Hausdorff space, onto `S`, is continuous on `S`.
* `continuousOn_invFunOn_family`: for a compact Hausdorff parameter space `T`, if
  `(t, x) ↦ G t x` is continuous on `T × S` and each `G t` is a bijection of `S`, then
  `(t, w) ↦ (G t)⁻¹ w` is continuous on `T × S` (apply the previous lemma to
  `(t, x) ↦ (t, G t x)` on the compact set `T × S`).
* `continuousOn_of_uniform_modulus`: a family that is uniformly equicontinuous on `S` and
  continuous in the parameter at the points of a dense subset of `S` is jointly continuous on
  `T × S`.
-/

open Set Function Filter Topology

namespace Thurston.MS

/-- The inverse of a continuous injective map of a compact set `s` onto itself is continuous. -/
theorem continuousOn_invFunOn_of_isCompact' {α : Type*} [TopologicalSpace α] [T2Space α]
    [Nonempty α] {F : α → α} {s : Set α} (hs : IsCompact s) (hc : ContinuousOn F s)
    (hi : InjOn F s) (himg : F '' s = s) : ContinuousOn (Function.invFunOn F s) s := by
  have hsurj : SurjOn F s s := by intro w hw; rw [himg]; exact hw
  rw [continuousOn_iff_isClosed]
  intro t ht
  refine ⟨F '' (t ∩ s), ((hs.inter_left ht).image_of_continuousOn
    (hc.mono inter_subset_right)).isClosed, ?_⟩
  ext w
  simp only [mem_inter_iff, mem_preimage, mem_image]
  constructor
  · rintro ⟨hwt, hws⟩
    exact ⟨⟨_, ⟨hwt, hsurj.mapsTo_invFunOn hws⟩, hsurj.rightInvOn_invFunOn hws⟩, hws⟩
  · rintro ⟨⟨z, ⟨hzt, hzs⟩, rfl⟩, hws⟩
    exact ⟨by rw [hi.leftInvOn_invFunOn hzs]; exact hzt, hws⟩

/-- **Joint continuity of inverses.** Let `T` be compact Hausdorff and `S` a compact subset of a
Hausdorff space. If `(t, x) ↦ G t x` is continuous on `T × S` and every `G t` maps `S`
bijectively onto itself, then `(t, w) ↦ (G t)⁻¹ w` is continuous on `T × S`. -/
theorem continuousOn_invFunOn_family {T α : Type*} [TopologicalSpace T] [CompactSpace T]
    [T2Space T] [Nonempty T] [TopologicalSpace α] [T2Space α] [Nonempty α] {S : Set α}
    (hS : IsCompact S) {G : T → α → α}
    (hc : ContinuousOn (fun p : T × α => G p.1 p.2) (univ ×ˢ S))
    (hi : ∀ t, InjOn (G t) S) (himg : ∀ t, G t '' S = S) :
    ContinuousOn (fun p : T × α => Function.invFunOn (G p.1) S p.2) (univ ×ˢ S) := by
  set Φ : T × α → T × α := fun p => (p.1, G p.1 p.2) with hΦ
  have hK : IsCompact (univ ×ˢ S : Set (T × α)) := isCompact_univ.prod hS
  have hΦc : ContinuousOn Φ (univ ×ˢ S) := continuousOn_fst.prodMk hc
  have hΦi : InjOn Φ (univ ×ˢ S) := by
    rintro ⟨t, x⟩ ⟨-, hx⟩ ⟨t', y⟩ ⟨-, hy⟩ h
    simp only [hΦ, Prod.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    exact Prod.ext rfl (hi t hx hy h2)
  have hΦs : Φ '' (univ ×ˢ S) = univ ×ˢ S := by
    ext ⟨t, w⟩
    constructor
    · rintro ⟨⟨t', x⟩, ⟨-, hx⟩, he⟩
      simp only [hΦ, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨mem_univ _, himg t' ▸ mem_image_of_mem _ hx⟩
    · rintro ⟨-, hw⟩
      rw [← himg t] at hw
      obtain ⟨x, hx, rfl⟩ := hw
      exact ⟨(t, x), ⟨mem_univ _, hx⟩, rfl⟩
  have hinv := continuousOn_invFunOn_of_isCompact' hK hΦc hΦi hΦs
  have hsurj : SurjOn Φ (univ ×ˢ S) (univ ×ˢ S) := fun w hw => by rw [hΦs]; exact hw
  refine (continuous_snd.comp_continuousOn hinv).congr ?_
  rintro ⟨t, w⟩ ⟨-, hw⟩
  have hsurjt : SurjOn (G t) S S := fun w hw => by rw [himg t]; exact hw
  have hmem : ((t, w) : T × α) ∈ univ ×ˢ S := ⟨mem_univ _, hw⟩
  have h1 := hsurj.rightInvOn_invFunOn hmem
  have h2 := hsurj.mapsTo_invFunOn hmem
  set q := Function.invFunOn Φ (univ ×ˢ S) (t, w) with hq
  have hq1 : q.1 = t := congrArg Prod.fst h1
  have hq2 : G q.1 q.2 = w := congrArg Prod.snd h1
  rw [hq1] at hq2
  exact hi t (hsurjt.mapsTo_invFunOn hw) h2.2
    ((hsurjt.rightInvOn_invFunOn hw).trans hq2.symm)

/-- **Joint continuity from a uniform modulus.** If the family `G t` is uniformly equicontinuous
on `S`, and `t ↦ G t x` is continuous for every `x` in a subset `D ⊆ S` dense in `S`, then
`(t, x) ↦ G t x` is continuous on `T × S`. -/
theorem continuousOn_of_uniform_modulus {T α β : Type*} [TopologicalSpace T]
    [PseudoMetricSpace α] [PseudoMetricSpace β] {G : T → α → β} {S D : Set α} (hDS : D ⊆ S)
    (hSD : S ⊆ closure D)
    (hmod : ∀ ε > 0, ∃ δ > 0, ∀ t, ∀ x ∈ S, ∀ y ∈ S, dist x y < δ → dist (G t x) (G t y) < ε)
    (hpt : ∀ x ∈ D, Continuous fun t => G t x) :
    ContinuousOn (fun p : T × α => G p.1 p.2) (univ ×ˢ S) := by
  rintro ⟨t₀, x₀⟩ ⟨-, hx₀⟩
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hG⟩ := hmod (ε / 3) (by positivity)
  obtain ⟨w, hwD, hw⟩ : ∃ w ∈ D, dist x₀ w < δ / 2 := by
    obtain ⟨w, hw, h⟩ := Metric.mem_closure_iff.1 (hSD hx₀) (δ / 2) (by positivity)
    exact ⟨w, hw, h⟩
  have h1 : ∀ᶠ t in 𝓝 t₀, dist (G t w) (G t₀ w) < ε / 3 :=
    Metric.tendsto_nhds.1 ((hpt w hwD).tendsto t₀) _ (by positivity)
  have h1' : ∀ᶠ p : T × α in 𝓝 (t₀, x₀), dist (G p.1 w) (G t₀ w) < ε / 3 :=
    (continuous_fst.tendsto (t₀, x₀)).eventually h1
  have h2 : ∀ᶠ p : T × α in 𝓝 (t₀, x₀), dist p.2 x₀ < δ / 2 :=
    (continuous_snd.tendsto (t₀, x₀)).eventually (Metric.ball_mem_nhds x₀ (by positivity))
  filter_upwards [nhdsWithin_le_nhds h1', nhdsWithin_le_nhds h2, self_mem_nhdsWithin]
    with p hp1 hp2 hpS
  have hwS : w ∈ S := hDS hwD
  have hpw : dist p.2 w < δ := by
    calc dist p.2 w ≤ dist p.2 x₀ + dist x₀ w := dist_triangle _ _ _
      _ < δ := by linarith
  have e1 := hG p.1 p.2 hpS.2 w hwS hpw
  have e3 := hG t₀ w hwS x₀ hx₀ (by rw [dist_comm]; linarith)
  calc dist (G p.1 p.2) (G t₀ x₀)
      ≤ dist (G p.1 p.2) (G p.1 w) + dist (G p.1 w) (G t₀ w) + dist (G t₀ w) (G t₀ x₀) :=
        dist_triangle4 _ _ _ _
    _ < ε := by linarith

end Thurston.MS
