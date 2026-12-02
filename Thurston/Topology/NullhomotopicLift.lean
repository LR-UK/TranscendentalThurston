module

public import Thurston.Topology.DiscCoverDisc
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

@[expose] public section

/-! # Closed lifts of null-homotopic loops (Epstein, Theorem 1.7)

* `Path.Homotopic.map_refl_of_homotopy_const`: a null-homotopic map sends every loop to a
  null-homotopic loop (from Mathlib's `Path.Homotopic.map_trans_evalAt`).
* `range_map_eq_bot_of_nullhomotopic`: hence its map on `π₁` is trivial (via Tau Ceti's
  `FundamentalGroup.map_range_eq_bot_iff`).
* `MS.IsHoloDiscCover.exists_closed_lift`: a null-homotopic loop in `X ∖ A` lifts to a closed
  loop in the disc (Mathlib's lifting criterion `existsUnique_continuousMap_lifts_of_range_le`);
  for a simple loop the lift is simple and its image in the plane (via `Homeomorph.unitBall`) is a
  Jordan curve.
* `MS.IsHoloDiscCover.exists_embedded_disc`: **Epstein, Theorem 1.7** for `X ∖ A`. A
  null-homotopic simple closed curve bounds an embedded disc: the projection is injective on the
  lifted Jordan disc (`IsHoloDiscCover.injOn_lifted_disc`).
-/

open Set Metric Complex

noncomputable section

namespace Thurston

open TauCeti

/-- A map homotopic to a constant sends every loop to a null-homotopic loop. -/
theorem map_homotopic_refl_of_homotopy_const {A Y : Type*} [TopologicalSpace A]
    [TopologicalSpace Y] {f : C(A, Y)} {y : Y} (F : f.Homotopy (ContinuousMap.const A y))
    {a : A} (γ : Path a a) : (γ.map f.continuous).Homotopic (Path.refl (f a)) := by
  have h := Path.Homotopic.map_trans_evalAt F γ
  have hc : γ.map (ContinuousMap.const A y).continuous = Path.refl y := by ext; rfl
  rw [hc] at h
  set e := F.evalAt a
  have h2 : ((γ.map f.continuous).trans e).Homotopic ((Path.refl (f a)).trans e) :=
    (h.trans ⟨Path.Homotopy.transRefl e⟩).trans ⟨(Path.Homotopy.reflTrans e).symm⟩
  have h3 := h2.hcomp (Path.Homotopic.refl e.symm)
  have hL : (((γ.map f.continuous).trans e).trans e.symm).Homotopic (γ.map f.continuous) :=
    Path.Homotopic.trans ⟨Path.Homotopy.transAssoc _ _ _⟩
      (Path.Homotopic.trans ((Path.Homotopic.refl _).hcomp ⟨(Path.Homotopy.reflTransSymm e).symm⟩)
        ⟨Path.Homotopy.transRefl _⟩)
  have hR : (((Path.refl (f a)).trans e).trans e.symm).Homotopic (Path.refl (f a)) :=
    Path.Homotopic.trans ⟨Path.Homotopy.transAssoc _ _ _⟩
      (Path.Homotopic.trans ⟨Path.Homotopy.reflTrans _⟩ ⟨(Path.Homotopy.reflTransSymm e).symm⟩)
  exact hL.symm.trans (h3.trans hR)

/-- A null-homotopic map induces the trivial map on fundamental groups. -/
theorem range_map_eq_bot_of_nullhomotopic {A Y : Type*} [TopologicalSpace A]
    [TopologicalSpace Y] {f : C(A, Y)} (hf : f.Nullhomotopic) (a : A) :
    (FundamentalGroup.map f a).range = ⊥ := by
  obtain ⟨y, ⟨F⟩⟩ := hf
  exact (TauCeti.FundamentalGroup.map_range_eq_bot_iff f a).2
    fun γ => map_homotopic_refl_of_homotopy_const F γ



instance instLocallyPathConnectedSpaceCircle : LocallyPathConnectedSpace Circle :=
  ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 1)) Circle

/-- The circle itself is a Jordan curve. -/
theorem isJordanCurve_univ_circle : IsJordanCurve (univ : Set Circle) :=
  isJordanCurve_iff.2 ⟨Homeomorph.Set.univ Circle⟩

/-- The range of a continuous injective loop in a Hausdorff space is a Jordan curve. -/
theorem isJordanCurve_range {Y : Type*} [TopologicalSpace Y] [T2Space Y] {Γ : Circle → Y}
    (hc : Continuous Γ) (hi : Function.Injective Γ) : IsJordanCurve (range Γ) := by
  rw [← image_univ]
  exact isJordanCurve_univ_circle.image hc.continuousOn hi.injOn

namespace MS.IsHoloDiscCover

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {A : Set X} {π : ℂ → X}
  (hπ : MS.IsHoloDiscCover A π)
include hπ

/-- **Closed lift of a null-homotopic loop.** A loop in `X ∖ A` that is null-homotopic in
`X ∖ A` lifts to a closed loop in the disc. -/
theorem exists_closed_lift (γ : C(Circle, (Aᶜ : Set X))) (hnull : γ.Nullhomotopic) :
    ∃ Γ : C(Circle, ball (0 : ℂ) 1), ∀ t, π (Γ t) = γ t := by
  have cov := hπ.isCoveringMapOn.isCoveringMap_restrictPreimage
  obtain ⟨w, hw, hwγ⟩ := hπ.surj _ (γ 1).2
  let e₀ : ((fun w : ball (0 : ℂ) 1 => π w) ⁻¹' Aᶜ) :=
    ⟨⟨w, mem_ball_zero_iff.2 hw⟩, show π w ∈ Aᶜ from hwγ ▸ (γ 1).2⟩
  have he : Aᶜ.restrictPreimage (fun w : ball (0 : ℂ) 1 => π w) e₀ = γ 1 := Subtype.ext hwγ
  obtain ⟨F, ⟨-, hF⟩, -⟩ := cov.existsUnique_continuousMap_lifts_of_range_le he
    (by rw [range_map_eq_bot_of_nullhomotopic hnull]; exact bot_le)
  refine ⟨⟨fun t => (F t).1, continuous_subtype_val.comp F.continuous⟩, fun t => ?_⟩
  have := congrArg Subtype.val (congrFun hF t)
  exact this

/-- **A simple null-homotopic loop has a simple closed lift, a Jordan curve in the plane.** -/
theorem exists_jordan_lift (γ : C(Circle, (Aᶜ : Set X))) (hnull : γ.Nullhomotopic)
    (hinj : Function.Injective γ) :
    ∃ Γ : C(Circle, ball (0 : ℂ) 1), (∀ t, π (Γ t) = γ t) ∧ Function.Injective Γ ∧
      IsJordanCurve (Homeomorph.unitBall.symm '' range Γ) := by
  obtain ⟨Γ, hΓ⟩ := hπ.exists_closed_lift γ hnull
  have hΓi : Function.Injective Γ := fun s t h =>
    hinj (Subtype.ext (by rw [← hΓ s, ← hΓ t, h]))
  exact ⟨Γ, hΓ, hΓi, (isJordanCurve_range Γ.continuous hΓi).image_homeomorph _⟩

/-- **Epstein, Theorem 1.7, for `X ∖ A`.** A simple closed curve in `X ∖ A`, null-homotopic in
`X ∖ A`, bounds an embedded closed disc in `X ∖ A`. The open disc has open image (invariance of
domain, Tau Ceti), and the boundary is parametrised pointwise: `Φ (g t) = γ t` with `|g t| = 1`. -/
theorem exists_embedded_disc (γ : C(Circle, (Aᶜ : Set X))) (hnull : γ.Nullhomotopic)
    (hinj : Function.Injective γ) :
    ∃ Φ : ℂ → X, Continuous Φ ∧ InjOn Φ (closedBall 0 1) ∧
      Φ '' sphere 0 1 = range (fun t => (γ t : X)) ∧ MapsTo Φ (closedBall 0 1) Aᶜ ∧
      IsOpen (Φ '' ball 0 1) ∧
      ∃ g : C(Circle, ℂ), (∀ t, g t ∈ sphere (0 : ℂ) 1) ∧ ∀ t, Φ (g t) = γ t := by
  obtain ⟨Γ, hΓ, hΓi, hJ⟩ := hπ.exists_jordan_lift γ hnull hinj
  obtain ⟨e, hes, -, heb⟩ := hJ.exists_homeomorph_image_sphere
  have hinjD := hπ.injOn_lifted_disc hJ
    (fun s hs t ht h => by
      obtain ⟨s, rfl⟩ := hs; obtain ⟨t, rfl⟩ := ht
      have : γ s = γ t := Subtype.ext (by simpa [hΓ] using h)
      rw [hinj this])
  have hπc : Continuous fun w : ball (0 : ℂ) 1 => π w :=
    continuousOn_iff_continuous_domRestrict.1 hπ.continuousOn_ball
  have hΦc : Continuous fun z => π (Homeomorph.unitBall (e z)) :=
    hπc.comp (Homeomorph.unitBall.continuous.comp e.continuous)
  have hΦi : InjOn (fun z => π (Homeomorph.unitBall (e z))) (closedBall 0 1) := by
    intro z hz z' hz' h
    have hmem : ∀ z ∈ closedBall (0 : ℂ) 1, Homeomorph.unitBall (e z) ∈
        Homeomorph.unitBall.symm ⁻¹' filledHull (Homeomorph.unitBall.symm '' range Γ) :=
      fun z hz => by
        simp only [mem_preimage, Homeomorph.symm_apply_apply]
        exact heb ▸ mem_image_of_mem e hz
    exact e.injective (Homeomorph.unitBall.injective (hinjD (hmem z hz) (hmem z' hz') h))
  refine ⟨fun z => π (Homeomorph.unitBall (e z)), hΦc, hΦi, ?_, ?_, ?_, ?_⟩
  · rw [show (fun z => π (Homeomorph.unitBall (e z))) =
        (fun w : ball (0 : ℂ) 1 => π w) ∘ Homeomorph.unitBall ∘ e from rfl,
      image_comp, image_comp, hes,
      Homeomorph.image_symm, Homeomorph.image_preimage, ← range_comp]
    ext x; simp [hΓ]
  · intro z _
    exact hπ.not_mem _ (mem_ball_zero_iff.1 (Homeomorph.unitBall (e z)).2)
  · exact isOpen_ball.image_of_continuousOn_of_injOn (M := ℂ) (E := ℂ) (F := ℂ) hΦc.continuousOn
      (hΦi.mono ball_subset_closedBall) rfl
  · refine ⟨⟨fun t => e.symm (Homeomorph.unitBall.symm (Γ t)), by fun_prop⟩, fun t => ?_, fun t => ?_⟩
    · have : Homeomorph.unitBall.symm (Γ t) ∈ e '' sphere 0 1 := hes ▸ mem_image_of_mem _ (mem_range_self t)
      obtain ⟨z, hz, hz'⟩ := this
      show e.symm _ ∈ _
      rw [← hz', e.symm_apply_apply]; exact hz
    · show π (Homeomorph.unitBall (e (e.symm _))) = _
      rw [e.apply_symm_apply, Homeomorph.apply_symm_apply, hΓ]

end MS.IsHoloDiscCover
end Thurston
