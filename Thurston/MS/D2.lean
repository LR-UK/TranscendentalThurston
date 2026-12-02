module

public import Thurston.MS.FinalQC
public import Thurston.MS.ExtendIsotopy

@[expose] public section

/-! # D2: a quasiconformal ambient isotopy covering a marking change

Let `X` be a compact Riemann surface, `A ⊂ X` finite, `π` a holomorphic covering of `X ∖ A` by
the disc, and `h : X ≃ₜ X` a `K`-quasiconformal homeomorphism isotopic to the identity relative
to `A`. Let `Y` be a Riemann surface, `U ⊆ Y` open and `g|U : U → X ∖ A` a holomorphic covering
with holomorphic local inverses, such that every frontier point of `U` has a comparison disc
covering. Then there is an ambient isotopy `Φ` of `Y`, the identity off `U` at all times, with
`Φ_0 = id`, `g ∘ Φ_1 = h ∘ g` on `U` and `Φ_1` `K`-quasiconformal
(`exists_qc_ambientIsotopy_of_isotopicToIdRel`).

* **Wrapper** (`exists_deckEquivIsotopy_pair_of_hasDeckLift`): the Earle–McMullen isotopy
  `H` of `exists_equivariant_isotopy_of_hasDeckLift` and its inverse
  `H'_t = (H_t|closed disc)⁻¹` are deck-equivariant isotopies (`IsDeckEquivIsotopy`) of bounded
  hyperbolic displacement.
* **T3 + T4** (`exists_ambientIsotopy_extendById_of_equivariant`) give `Φ`.
* **T5** (`isKQuasiconformal_of_comm`) gives quasiconformality of `Φ_1`.
-/

open Set Metric Filter Topology Complex TauCeti unitInterval
open scoped Manifold ContDiff

noncomputable section

namespace Thurston.MS

/-- **The equivariant isotopy and its inverse.** In the setting of
`exists_equivariant_isotopy_of_hasDeckLift`, the Earle–McMullen isotopy `H` and
`H'_t = invFunOn (H t) (closedBall 0 1)` are mutually inverse deck-equivariant isotopies of the
disc with hyperbolic displacement at most `C`, and `π ∘ H_1 = h ∘ π` on the disc. -/
theorem exists_deckEquivIsotopy_pair_of_hasDeckLift {X : Type*} [TopologicalSpace X]
    [T2Space X] [CompactSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] {A : Set X}
    (hA : A.Finite) {π : ℂ → X} (hπ : IsHoloDiscCover A π) {K : ℝ} {h : X ≃ₜ X}
    (hK : IsKQuasiconformal K h) (hlift : HasDeckLift π h) :
    ∃ (H : I → ℂ → ℂ) (C : ℝ), IsDeckEquivIsotopy π H ∧
      IsDeckEquivIsotopy π (fun t => Function.invFunOn (H t) (closedBall 0 1)) ∧
      (∀ t z, ‖z‖ < 1 → Function.invFunOn (H t) (closedBall 0 1) (H t z) = z) ∧
      (∀ t z, ‖z‖ < 1 → H t (Function.invFunOn (H t) (closedBall 0 1) z) = z) ∧
      (∀ t z, ‖z‖ < 1 → hyperbolicDist z (H t z) ≤ C) ∧
      (∀ t z, ‖z‖ < 1 → hyperbolicDist z (Function.invFunOn (H t) (closedBall 0 1) z) ≤ C) ∧
      (∀ w : ℂ, ‖w‖ < 1 → π (H 1 w) = h (π w)) := by
  obtain ⟨F, -, -, -, H, -, hFπ, -, -, -, -, -, -, hHc, hHd, hH'c, -, hH0, hH1, ⟨C, hC⟩, -,
    hdeck⟩ := exists_equivariant_isotopy_of_hasDeckLift hA hπ hK hlift
  set H' : I → ℂ → ℂ := fun t => Function.invFunOn (H t) (closedBall 0 1) with hH'
  have hball : ∀ t z, ‖z‖ < 1 → ‖H t z‖ < 1 := fun t z hz => by
    have : H t z ∈ H t '' ball 0 1 := mem_image_of_mem _ (mem_ball_zero_iff.2 hz)
    rw [(hHd t).2.2.2] at this
    exact mem_ball_zero_iff.1 this
  have hinv : ∀ t z, ‖z‖ ≤ 1 → H' t (H t z) = z := fun t z hz =>
    (hHd t).2.1.leftInvOn_invFunOn (mem_closedBall_zero_iff.2 hz)
  have hsurj : ∀ t z, ‖z‖ < 1 → ∃ w, ‖w‖ < 1 ∧ H t w = z := fun t z hz => by
    have : z ∈ H t '' ball 0 1 := by rw [(hHd t).2.2.2]; exact mem_ball_zero_iff.2 hz
    obtain ⟨w, hw, hwz⟩ := this
    exact ⟨w, mem_ball_zero_iff.1 hw, hwz⟩
  have hsub : (univ : Set I) ×ˢ ball (0 : ℂ) 1 ⊆ univ ×ˢ closedBall 0 1 :=
    prod_mono subset_rfl ball_subset_closedBall
  refine ⟨H, C, ⟨hHc.mono hsub, hball, fun z hz => hH0 z hz.le,
    fun γ hγ hγπ t z hz => hdeck γ hγ hγπ t z hz.le⟩, ⟨hH'c.mono hsub, ?_, ?_, ?_⟩, ?_, ?_,
    fun t z hz => (hC t z hz).1, fun t z hz => (hC t z hz).2, ?_⟩
  · intro t z hz
    obtain ⟨w, hw, rfl⟩ := hsurj t z hz
    show ‖H' t (H t w)‖ < 1
    rw [hinv t w hw.le]
    exact hw
  · intro z hz
    show H' 0 z = z
    conv_lhs => rw [← hH0 z hz.le]
    exact hinv 0 z hz.le
  · intro γ hγ hγπ t z hz
    obtain ⟨w, hw, rfl⟩ := hsurj t z hz
    have hγw : ‖γ w‖ < 1 := isDiskAutPlus_mapsTo_disk γ hγ w hw
    show H' t (γ (H t w)) = γ (H' t (H t w))
    rw [hinv t w hw.le, ← hdeck γ hγ hγπ t w hw.le, hinv t (γ w) hγw.le]
  · intro t z hz
    exact hinv t z hz.le
  · intro t z hz
    obtain ⟨w, hw, rfl⟩ := hsurj t z hz
    show H t (H' t (H t w)) = H t w
    rw [hinv t w hw.le]
  · intro w hw
    rw [hH1 w hw.le]
    exact hFπ w hw

/-- An ambient isotopy which is the identity off `U` at all times is an isotopy rel every
`B ⊆ Y ∖ U` from the identity to its final slice. -/
theorem isotopicToIdRel_finalHomeomorph {Y : Type*} [TopologicalSpace Y] {U B : Set Y}
    {Φ : TauCeti.AmbientIsotopy Y} (hid : ∀ t y, y ∉ U → Φ.toContinuousMap (t, y) = y)
    (hB : B ⊆ Uᶜ) : IsotopicToIdRel B Φ.finalHomeomorph :=
  ⟨Φ, fun t b hb => hid t b (hB hb), fun x => (Φ.finalHomeomorph_apply x).symm⟩

/-- **D2.** Let `X` be a compact Riemann surface, `A ⊂ X` finite, `π` a holomorphic disc
covering of `X ∖ A`, and `h : X ≃ₜ X` `K`-quasiconformal and isotopic to the identity rel `A`.
Let `Y` be a Riemann surface, `U ⊆ Y` open, and `g : Y → X` holomorphic on `U`, with
`g|U : U → X ∖ A` a covering map with holomorphic local inverses, such that every frontier point
of `U` admits a comparison disc covering. Then there is an ambient isotopy `Φ` of `Y`, the
identity on `Y ∖ U` at all times, starting at the identity, with `g ∘ Φ_1 = h ∘ g` on `U`, and
`Φ_1` `K`-quasiconformal and isotopic to the identity rel every `B ⊆ Y ∖ U`. -/
theorem exists_qc_ambientIsotopy_of_hasDeckLift {X : Type*} [TopologicalSpace X]
    [T2Space X] [CompactSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] {A : Set X}
    (hA : A.Finite) {π : ℂ → X} (hπ : IsHoloDiscCover A π) {K : ℝ} {h : X ≃ₜ X}
    (hK : IsKQuasiconformal K h) (hlift : HasDeckLift π h)
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y] {U : Set Y}
    (hU : IsOpen U) {g : Y → X} (hgA : MapsTo g U Aᶜ)
    (hgc : IsCoveringMap (MapsTo.restrict g U Aᶜ hgA))
    (hgd : ∀ u ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g u)
    (hloc : ∀ u ∈ U, ∃ s : X → Y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) s (g u) ∧
      ∀ᶠ v in 𝓝 u, s (g v) = v)
    (hcomp : ∀ p ∈ frontier U, ∃ (B : Set Y) (πp : ℂ → Y), p ∉ B ∧ Disjoint U B ∧
      IsHoloDiscCover B πp) :
    ∃ Φ : AmbientIsotopy Y,
      (∀ t y, y ∉ U → Φ.toContinuousMap (t, y) = y) ∧
      (∀ y, Φ.toContinuousMap (0, y) = y) ∧
      (∀ u ∈ U, g (Φ.finalHomeomorph u) = h (g u)) ∧
      IsKQuasiconformal K Φ.finalHomeomorph ∧
      (∀ B ⊆ Uᶜ, IsotopicToIdRel B Φ.finalHomeomorph) := by
  obtain ⟨H, C, hH, hH', hinv, hinv', hd, hd', hπH⟩ :=
    exists_deckEquivIsotopy_pair_of_hasDeckLift hA hπ hK hlift
  obtain ⟨Φ, hid, -, -, -, h0, hfin⟩ := exists_ambientIsotopy_extendById_of_equivariant hπ hH
    hH' hinv hinv' hd hd' hU hgA hgc hloc hcomp
  have hfa : ∀ y, Φ.finalHomeomorph y = Φ.toContinuousMap (1, y) := fun y =>
    (Φ.finalHomeomorph_apply y).trans (Φ.final_apply y)
  have hcomm : ∀ u ∈ U, g (Φ.finalHomeomorph u) = h (g u) := fun u hu => by
    rw [hfa]; exact hfin h hπH u hu
  have hginj : ∀ u ∈ U, ∃ N ∈ 𝓝 u, InjOn g N := fun u hu => by
    obtain ⟨s, -, hs⟩ := hloc u hu
    refine ⟨_, hs, fun v hv w hw hvw => ?_⟩
    have e1 : s (g v) = v := hv
    have e2 : s (g w) = w := hw
    rw [← e1, ← e2, hvw]
  refine ⟨Φ, hid, h0, hcomm, isKQuasiconformal_of_comm hU (f := Φ.finalHomeomorph)
    (fun y hy => (hfa y).trans (hid 1 y hy)) hgd hginj hK hcomm, fun B hB => isotopicToIdRel_finalHomeomorph hid hB⟩

/-- **D2 when the frontier of `U` consists of punctures** (no comparison surfaces). -/
theorem exists_qc_ambientIsotopy_of_hasDeckLift_punctured {X : Type*} [TopologicalSpace X]
    [T2Space X] [CompactSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] {A : Set X}
    (hA : A.Finite) {π : ℂ → X} (hπ : IsHoloDiscCover A π) {K : ℝ} {h : X ≃ₜ X}
    (hK : IsKQuasiconformal K h) (hlift : HasDeckLift π h)
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y] {U : Set Y}
    (hU : IsOpen U) {g : Y → X} (hgA : MapsTo g U Aᶜ)
    (hgc : IsCoveringMap (MapsTo.restrict g U Aᶜ hgA))
    (hgd : ∀ u ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g u)
    (hloc : ∀ u ∈ U, ∃ s : X → Y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) s (g u) ∧
      ∀ᶠ v in 𝓝 u, s (g v) = v)
    (hpunct : ∀ p ∈ frontier U, ∀ᶠ y in 𝓝[≠] p, y ∈ U) :
    ∃ Φ : AmbientIsotopy Y,
      (∀ t y, y ∉ U → Φ.toContinuousMap (t, y) = y) ∧
      (∀ y, Φ.toContinuousMap (0, y) = y) ∧
      (∀ u ∈ U, g (Φ.finalHomeomorph u) = h (g u)) ∧
      IsKQuasiconformal K Φ.finalHomeomorph ∧
      (∀ B ⊆ Uᶜ, IsotopicToIdRel B Φ.finalHomeomorph) := by
  obtain ⟨H, C, hH, hH', hinv, hinv', hd, hd', hπH⟩ :=
    exists_deckEquivIsotopy_pair_of_hasDeckLift hA hπ hK hlift
  obtain ⟨Φ, hid, -, -, -, h0, hfin⟩ := exists_ambientIsotopy_extendById_of_equivariant_punctured hπ hH
    hH' hinv hinv' hd hd' hU hgA hgc hloc hpunct
  have hfa : ∀ y, Φ.finalHomeomorph y = Φ.toContinuousMap (1, y) := fun y =>
    (Φ.finalHomeomorph_apply y).trans (Φ.final_apply y)
  have hcomm : ∀ u ∈ U, g (Φ.finalHomeomorph u) = h (g u) := fun u hu => by
    rw [hfa]; exact hfin h hπH u hu
  have hginj : ∀ u ∈ U, ∃ N ∈ 𝓝 u, InjOn g N := fun u hu => by
    obtain ⟨s, -, hs⟩ := hloc u hu
    refine ⟨_, hs, fun v hv w hw hvw => ?_⟩
    have e1 : s (g v) = v := hv
    have e2 : s (g w) = w := hw
    rw [← e1, ← e2, hvw]
  refine ⟨Φ, hid, h0, hcomm, isKQuasiconformal_of_comm hU (f := Φ.finalHomeomorph)
    (fun y hy => (hfa y).trans (hid 1 y hy)) hgd hginj hK hcomm, fun B hB => isotopicToIdRel_finalHomeomorph hid hB⟩

/-- **D2** from an isotopy rel `A` (the original form). -/
theorem exists_qc_ambientIsotopy_of_isotopicToIdRel {X : Type*} [TopologicalSpace X]
    [T2Space X] [CompactSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] {A : Set X}
    (hA : A.Finite) {π : ℂ → X} (hπ : IsHoloDiscCover A π) {K : ℝ} {h : X ≃ₜ X}
    (hK : IsKQuasiconformal K h) (hiso : IsotopicToIdRel A h)
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y] {U : Set Y}
    (hU : IsOpen U) {g : Y → X} (hgA : MapsTo g U Aᶜ)
    (hgc : IsCoveringMap (MapsTo.restrict g U Aᶜ hgA))
    (hgd : ∀ u ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g u)
    (hloc : ∀ u ∈ U, ∃ s : X → Y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) s (g u) ∧
      ∀ᶠ v in 𝓝 u, s (g v) = v)
    (hcomp : ∀ p ∈ frontier U, ∃ (B : Set Y) (πp : ℂ → Y), p ∉ B ∧ Disjoint U B ∧
      IsHoloDiscCover B πp) :
    ∃ Φ : AmbientIsotopy Y,
      (∀ t y, y ∉ U → Φ.toContinuousMap (t, y) = y) ∧
      (∀ y, Φ.toContinuousMap (0, y) = y) ∧
      (∀ u ∈ U, g (Φ.finalHomeomorph u) = h (g u)) ∧
      IsKQuasiconformal K Φ.finalHomeomorph ∧
      (∀ B ⊆ Uᶜ, IsotopicToIdRel B Φ.finalHomeomorph) :=
  exists_qc_ambientIsotopy_of_hasDeckLift hA hπ hK (hasDeckLift_of_isotopicToIdRel hπ hiso) hU
    hgA hgc hgd hloc hcomp

end Thurston.MS
