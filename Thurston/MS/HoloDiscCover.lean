module

public import Thurston.MS.CuspFixed
public import Thurston.MS.BoundaryFix
public import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Classification
public import TauCeti.Analysis.Complex.Conformal.Poincare.Topology
public import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Isometry

@[expose] public section

/-! # Holomorphic coverings of a punctured surface by the unit disc

Let `X` be a complex manifold of dimension one, `A ⊆ X`, and `π : ℂ → X`. The hypothesis
bundle `IsHoloDiscCover A π` says that `π` restricted to the unit disc `Δ` is a holomorphic
covering of `X ∖ A` with holomorphic local inverses. It is phrased directly on `X` (there is no
subtype for `X ∖ A`): `π` maps `Δ` into `Aᶜ`, onto `Aᶜ`, is a covering map over `Aᶜ`, and near
every point of `Δ` it has a holomorphic local inverse.

From these hypotheses:
* lifts of continuous maps from convex open sets `U ⊆ ℂ` into `Aᶜ` exist and are unique once one
  value is prescribed (`exists_lift`, `eqOn_of_lift`);
* lifts of holomorphic maps are holomorphic (`differentiableAt_of_lift`);
* the deck group acts transitively on fibres by disc automorphisms `IsDiskAutPlus`
  (`exists_deck`), and these are hyperbolic isometries (`hyperbolicDist_diskAutPlus`).
-/

open Set Metric Filter Topology Complex
open scoped Manifold

namespace Thurston.MS

/-- `π` restricted to the unit disc is a holomorphic covering of `X ∖ A`, with holomorphic local
inverses. -/
structure IsHoloDiscCover {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] (A : Set X)
    (π : ℂ → X) : Prop where
  /-- `π` maps the disc into `X ∖ A`. -/
  not_mem : ∀ w : ℂ, ‖w‖ < 1 → π w ∉ A
  /-- `π` maps the disc onto `X ∖ A`. -/
  surj : ∀ y : X, y ∉ A → ∃ w : ℂ, ‖w‖ < 1 ∧ π w = y
  /-- `π : Δ → X` is a covering map over `X ∖ A`. -/
  isCoveringMapOn : IsCoveringMapOn (fun w : ball (0 : ℂ) 1 => π w) Aᶜ
  /-- `π` is holomorphic on the disc. -/
  mdiff : ∀ w : ℂ, ‖w‖ < 1 → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) π w
  /-- Holomorphic local inverses: a section `s` of `π` near `π w`, holomorphic at `π w`, with
  values in the disc, and with `s ∘ π = id` near `w`. -/
  localInv : ∀ w : ℂ, ‖w‖ < 1 → ∃ s : X → ℂ, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) s (π w) ∧
    (∀ᶠ y in 𝓝 (π w), ‖s y‖ < 1 ∧ π (s y) = y) ∧ ∀ᶠ z in 𝓝 w, s (π z) = z

/-- Disc automorphisms are hyperbolic isometries. -/
theorem hyperbolicDist_diskAutPlus {γ : ℂ → ℂ} (hγ : IsDiskAutPlus γ) {z w : ℂ} (hz : ‖z‖ < 1)
    (hw : ‖w‖ < 1) : TauCeti.hyperbolicDist (γ z) (γ w) = TauCeti.hyperbolicDist z w := by
  obtain ⟨lam, a, hlam, ha, hγeq⟩ := hγ
  rw [TauCeti.hyperbolicDist_def, TauCeti.hyperbolicDist_def, hγeq, hγeq,
    TauCeti.pseudoHyperbolicExpr_const_mul hlam]
  exact congrArg Real.artanh (TauCeti.pseudoHyperbolicExpr_unitDiscMoebiusFormula_of_norm_lt_one
    ha (mem_ball_zero_iff.2 hz) (mem_ball_zero_iff.2 hw))

/-- The hyperbolic distance is jointly continuous at points of `Δ × Δ`. -/
theorem continuousAt_hyperbolicDist {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    ContinuousAt (fun p : ℂ × ℂ => TauCeti.hyperbolicDist p.1 p.2) (a, b) :=
  TauCeti.continuousOn_hyperbolicDist.continuousAt (prod_mem_nhds
    (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 ha)) (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hb)))

namespace IsHoloDiscCover

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {A : Set X} {π : ℂ → X}
  (hπ : IsHoloDiscCover A π)
include hπ

theorem continuousAt {w : ℂ} (hw : ‖w‖ < 1) : ContinuousAt π w :=
  (hπ.mdiff w hw).continuousAt

theorem continuousOn_ball : ContinuousOn π (ball 0 1) := fun _ hw =>
  (hπ.continuousAt (mem_ball_zero_iff.1 hw)).continuousWithinAt

/-- **Existence of lifts** from convex open sets. -/
theorem exists_lift {U : Set ℂ} (hUo : IsOpen U) (hUc : Convex ℝ U) {f : ℂ → X}
    (hf : ContinuousOn f U) (hfA : ∀ z ∈ U, f z ∉ A) {z₀ e₀ : ℂ} (hz₀ : z₀ ∈ U)
    (he₀ : ‖e₀‖ < 1) (hfe : π e₀ = f z₀) :
    ∃ G : ℂ → ℂ, ContinuousOn G U ∧ (∀ z ∈ U, ‖G z‖ < 1 ∧ π (G z) = f z) ∧ G z₀ = e₀ := by
  classical
  have := hUc.contractibleSpace ⟨z₀, hz₀⟩
  have := hUo.locallyPathConnectedSpace
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := hπ.isCoveringMapOn.existsUnique_continuousMap_lifts
    (⟨U.domRestrict f, hf.domRestrict⟩ : C(U, X)) (a₀ := ⟨z₀, hz₀⟩)
    (e₀ := (⟨e₀, mem_ball_zero_iff.2 he₀⟩ : ball (0 : ℂ) 1)) hfe (fun z => hfA z z.2)
  refine ⟨fun z => if h : z ∈ U then (F ⟨z, h⟩ : ℂ) else 0, ?_, fun z hz => ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : U.domRestrict (fun z => if h : z ∈ U then (F ⟨z, h⟩ : ℂ) else 0) =
        fun z => (F z : ℂ) := by
      funext z
      simp [z.2]
    rw [this]
    exact continuous_subtype_val.comp F.continuous
  · simp only [hz, dite_true]
    refine ⟨mem_ball_zero_iff.1 (F ⟨z, hz⟩).2, ?_⟩
    exact congrFun hF ⟨z, hz⟩
  · simp [hz₀, hF0]

/-- **Uniqueness of lifts** on convex open sets. -/
theorem eqOn_of_lift {U : Set ℂ} (hUo : IsOpen U) (hUc : Convex ℝ U) {G₁ G₂ : ℂ → ℂ}
    (h₁ : ContinuousOn G₁ U) (h₂ : ContinuousOn G₂ U) (h₁Δ : ∀ z ∈ U, ‖G₁ z‖ < 1)
    (h₂Δ : ∀ z ∈ U, ‖G₂ z‖ < 1) (hπG : ∀ z ∈ U, π (G₁ z) = π (G₂ z)) {z₀ : ℂ} (hz₀ : z₀ ∈ U)
    (h0 : G₁ z₀ = G₂ z₀) : EqOn G₁ G₂ U := by
  have := hUc.contractibleSpace ⟨z₀, hz₀⟩
  have := hUo.locallyPathConnectedSpace
  let F₁ : C(U, ball (0 : ℂ) 1) := ⟨fun z => ⟨G₁ z, mem_ball_zero_iff.2 (h₁Δ z z.2)⟩,
    h₁.domRestrict.subtype_mk _⟩
  let F₂ : C(U, ball (0 : ℂ) 1) := ⟨fun z => ⟨G₂ z, mem_ball_zero_iff.2 (h₂Δ z z.2)⟩,
    h₂.domRestrict.subtype_mk _⟩
  have hcont : ContinuousOn (fun z => π (G₁ z)) U :=
    hπ.continuousOn_ball.comp h₁ fun z hz => mem_ball_zero_iff.2 (h₁Δ z hz)
  obtain ⟨F, -, huniq⟩ := hπ.isCoveringMapOn.existsUnique_continuousMap_lifts
    (⟨U.domRestrict (fun z => π (G₁ z)), hcont.domRestrict⟩ : C(U, X)) (a₀ := ⟨z₀, hz₀⟩)
    (e₀ := F₁ ⟨z₀, hz₀⟩) rfl (fun z => hπ.not_mem _ (h₁Δ z z.2))
  have e1 := huniq F₁ ⟨rfl, funext fun _ => rfl⟩
  have e2 := huniq F₂ ⟨Subtype.ext h0.symm, funext fun z => (hπG z z.2).symm⟩
  intro z hz
  exact congrArg (fun F : C(U, ball (0 : ℂ) 1) => ((F ⟨z, hz⟩ : ball (0 : ℂ) 1) : ℂ))
    (e1.trans e2.symm)

/-- **Lifts of holomorphic maps are holomorphic.** -/
theorem differentiableAt_of_lift {G : ℂ → ℂ} {g : ℂ → X} {z : ℂ} (hGc : ContinuousAt G z)
    (hGz : ‖G z‖ < 1) (hlift : ∀ᶠ z' in 𝓝 z, π (G z') = g z')
    (hg : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g z) : DifferentiableAt ℂ G z := by
  obtain ⟨s, hs, -, hsπ⟩ := hπ.localInv (G z) hGz
  have hgz : g z = π (G z) := hlift.self_of_nhds.symm
  have hev : G =ᶠ[𝓝 z] (s ∘ g) := by
    filter_upwards [hlift, hGc.eventually hsπ] with z' h1 h2
    simp only [Function.comp_apply, ← h1, h2]
  have hs' : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) s (g z) := by rw [hgz]; exact hs
  have hsg : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (s ∘ g) z := hs'.comp z hg
  exact (mdifferentiableAt_iff_differentiableAt.1 hsg).congr_of_eventuallyEq hev

/-- A lift of `π` itself over the disc is holomorphic on the disc. -/
theorem differentiableOn_of_lift_self {H : ℂ → ℂ} (hHc : ContinuousOn H (ball 0 1))
    (hH : ∀ z ∈ ball (0 : ℂ) 1, ‖H z‖ < 1 ∧ π (H z) = π z) :
    DifferentiableOn ℂ H (ball 0 1) := by
  intro z hz
  have hzn : ball (0 : ℂ) 1 ∈ 𝓝 z := isOpen_ball.mem_nhds hz
  refine (hπ.differentiableAt_of_lift (hHc.continuousAt hzn) (hH z hz).1 ?_
    (hπ.mdiff z (mem_ball_zero_iff.1 hz))).differentiableWithinAt
  filter_upwards [hzn] with z' hz' using (hH z' hz').2

/-- Two lifts of `π` over the disc that are inverse at one point are inverse everywhere. -/
theorem leftInv_of_lift_self {H H' : ℂ → ℂ} (hHc : ContinuousOn H (ball 0 1))
    (hH'c : ContinuousOn H' (ball 0 1))
    (hH : ∀ z ∈ ball (0 : ℂ) 1, ‖H z‖ < 1 ∧ π (H z) = π z)
    (hH' : ∀ z ∈ ball (0 : ℂ) 1, ‖H' z‖ < 1 ∧ π (H' z) = π z) {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (hHa : H' (H a) = a) : ∀ z ∈ ball (0 : ℂ) 1, H' (H z) = z := by
  have hmaps : MapsTo H (ball 0 1) (ball 0 1) := fun z hz => mem_ball_zero_iff.2 (hH z hz).1
  exact hπ.eqOn_of_lift isOpen_ball (convex_ball 0 1) (hH'c.comp hHc hmaps) continuousOn_id
    (fun z hz => (hH' _ (hmaps hz)).1) (fun z hz => mem_ball_zero_iff.1 hz)
    (fun z hz => by simp only [(hH' _ (hmaps hz)).2, (hH z hz).2]) ha
    (by simp only [hHa])

/-- **Deck transformations.** Two points of `Δ` over the same point of `X` are related by a
disc automorphism `γ` with `π ∘ γ = π` on `Δ`. -/
theorem exists_deck {w w' : ℂ} (hw : ‖w‖ < 1) (hw' : ‖w'‖ < 1) (h : π w = π w') :
    ∃ γ : ℂ → ℂ, IsDiskAutPlus γ ∧ γ w = w' ∧ ∀ z : ℂ, ‖z‖ < 1 → π (γ z) = π z := by
  have hwU : w ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hw
  have hw'U : w' ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hw'
  have hA : ∀ z ∈ ball (0 : ℂ) 1, π z ∉ A := fun z hz => hπ.not_mem z (mem_ball_zero_iff.1 hz)
  obtain ⟨G, hGc, hG, hGw⟩ := hπ.exists_lift isOpen_ball (convex_ball 0 1) hπ.continuousOn_ball
    hA hwU hw' h.symm
  obtain ⟨G', hG'c, hG', hG'w⟩ := hπ.exists_lift isOpen_ball (convex_ball 0 1)
    hπ.continuousOn_ball hA hw'U hw h
  have hleft := hπ.leftInv_of_lift_self hGc hG'c hG hG' hwU (by rw [hGw, hG'w])
  have hright := hπ.leftInv_of_lift_self hG'c hGc hG' hG hw'U (by rw [hG'w, hGw])
  obtain ⟨u, a, -, hform⟩ := TauCeti.exists_forall_unitDisc_eq_unitDiscStandardAutomorphismEquiv
    (hπ.differentiableOn_of_lift_self hGc hG) (hπ.differentiableOn_of_lift_self hG'c hG')
    (fun z hz => mem_ball_zero_iff.2 (hG z hz).1) (fun z hz => mem_ball_zero_iff.2 (hG' z hz).1)
    hleft hright
  have hγG : ∀ z : ℂ, ‖z‖ < 1 → (u : ℂ) * diskAut a z = G z := by
    intro z hz
    have h := hform (Complex.UnitDisc.mk z hz)
    rw [TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply, Complex.UnitDisc.coe_mk] at h
    rw [h]
    rfl
  refine ⟨fun z => (u : ℂ) * diskAut a z, ⟨u, a, Circle.norm_coe u, a.norm_lt_one, fun _ => rfl⟩,
    ?_, fun z hz => ?_⟩
  · show (u : ℂ) * diskAut a w = w'
    rw [hγG w hw, hGw]
  · show π ((u : ℂ) * diskAut a z) = π z
    rw [hγG z hz]
    exact (hG z (mem_ball_zero_iff.2 hz)).2

end IsHoloDiscCover

end Thurston.MS
