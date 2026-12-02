module

public import Thurston.Topology.NullhomotopicLift
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Thurston.Foliation.Basic
public import Thurston.Modulus.DiscAutConj
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

@[expose] public section

/-! # Periodic lifts of loops and their deck elements

Let `π` be a holomorphic disc cover of `X ∖ A` and `γ : ℝ → X ∖ A` a loop parametrised with
period `1`.

**Theorem** (`IsHoloDiscCover.exists_periodic_lift`). Through any point `w₀` over `γ(0)` there is a
lift `Γ : ℝ → 𝔻` and a deck transformation `g` (a homeomorphism of `𝔻` with `π ∘ g = π`) such that
`Γ(s + 1) = g(Γ(s))` for all `s`. This `g` is the deck element of the loop. Both `s ↦ Γ(s + 1)`
and `s ↦ g(Γ(s))` lift `γ` and agree at `0`, so they coincide by uniqueness of lifts (Mathlib's
lifting criterion for the simply connected, locally path-connected line).
-/

open Set Metric

noncomputable section

namespace Thurston

instance : SimplyConnectedSpace ℝ := SimplyConnectedSpace.ofContractible ℝ

namespace MS.IsHoloDiscCover

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {A : Set X} {π : ℂ → X}
  (hπ : MS.IsHoloDiscCover A π)
include hπ

/-- **Periodic lift of a loop, with its deck element.** -/
theorem exists_periodic_lift (γ : C(ℝ, (Aᶜ : Set X))) (hper : ∀ s, γ (s + 1) = γ s)
    (w₀ : ball (0 : ℂ) 1) (hw₀ : π w₀ = γ 0) :
    ∃ Γ : C(ℝ, ball (0 : ℂ) 1), Γ 0 = w₀ ∧ (∀ s, π (Γ s) = γ s) ∧
      ∃ g : ball (0 : ℂ) 1 ≃ₜ ball (0 : ℂ) 1, (∀ z : ball (0 : ℂ) 1, π (g z) = π z) ∧
        (∀ s, Γ (s + 1) = g (Γ s)) ∧
        ∃ G : ℂ → ℂ, IsDiskAutPlus G ∧ ∀ z : ball (0 : ℂ) 1, (g z : ℂ) = G z := by
  have cov := hπ.isCoveringMapOn.isCoveringMap_restrictPreimage
  set p := Aᶜ.restrictPreimage (fun w : ball (0 : ℂ) 1 => π w) with hp
  let e₀ : ((fun w : ball (0 : ℂ) 1 => π w) ⁻¹' Aᶜ) :=
    ⟨w₀, show π w₀ ∈ Aᶜ from hw₀ ▸ (γ 0).2⟩
  have he : p e₀ = γ 0 := Subtype.ext hw₀
  obtain ⟨F, ⟨hF0, hF⟩, huniq⟩ := cov.existsUnique_continuousMap_lifts γ 0 e₀ he
  have hFπ : ∀ s, π ((F s : ball (0 : ℂ) 1)) = γ s := fun s =>
    congrArg Subtype.val (congrFun hF s)
  -- the deck element carrying `F 0` to `F 1`
  obtain ⟨G, hG, hGx, hGπ⟩ := hπ.exists_deck (mem_ball_zero_iff.1 (F 0 : ball (0 : ℂ) 1).2)
    (mem_ball_zero_iff.1 (F 1 : ball (0 : ℂ) 1).2) (by
    rw [hFπ, hFπ, show (1 : ℝ) = 0 + 1 by ring, hper])
  set g := diskAutHomeomorph hG with hgdef
  have hg : ∀ z : ball (0 : ℂ) 1, π (g z) = π z := fun z => hGπ z (mem_ball_zero_iff.1 z.2)
  have hg01 : g (F 0) = F 1 := Subtype.ext hGx
  have hgpre : ∀ z : ((fun w : ball (0 : ℂ) 1 => π w) ⁻¹' Aᶜ),
      π (g z) ∈ Aᶜ := fun z => by rw [hg]; exact z.2
  -- two lifts of `γ` through `F 1`
  let G₁ : C(ℝ, ((fun w : ball (0 : ℂ) 1 => π w) ⁻¹' Aᶜ)) :=
    ⟨fun s => F (s + 1), by fun_prop⟩
  let G₂ : C(ℝ, ((fun w : ball (0 : ℂ) 1 => π w) ⁻¹' Aᶜ)) :=
    ⟨fun s => ⟨g (F s), hgpre (F s)⟩, by fun_prop⟩
  obtain ⟨G0, -, huniq'⟩ := cov.existsUnique_continuousMap_lifts γ 0 (F 1) (by
    apply Subtype.ext; show π _ = _; rw [hFπ, show (1 : ℝ) = 0 + 1 by ring, hper])
  have h1 : G₁ = G₂ := by
    have hG₁ := huniq' G₁ ⟨by simp [G₁], by
      ext s; show π ((F (s + 1) : ball (0 : ℂ) 1) : ℂ) = _; rw [hFπ, hper]⟩
    have hG₂ := huniq' G₂ ⟨by
      apply Subtype.ext; show g (F 0) = _; rw [← hg01], by
      ext s; show π (g _) = _; rw [hg, hFπ]⟩
    rw [hG₁, hG₂]
  refine ⟨⟨fun s => (F s : ball (0 : ℂ) 1), by fun_prop⟩, by simp [hF0, e₀], hFπ, g, hg,
    fun s => ?_, G, hG, fun z => rfl⟩
  have := congrArg Subtype.val (DFunLike.congr_fun h1 s)
  exact this

/-- **The deck element of an essential loop has no fixed point.** If it had one it would be the
identity (`deck_free`), the periodic lift would descend to a closed lift on the circle, and the
loop would be null-homotopic through the contractible disc. -/
theorem deck_ne_of_essential (γ : C(Circle, (Aᶜ : Set X))) (hess : IsEssentialLoop γ)
    (Γ : C(ℝ, ball (0 : ℂ) 1)) (hΓ : ∀ s, π (Γ s) = γ (Circle.exp (2 * Real.pi * s)))
    (g : ball (0 : ℂ) 1 ≃ₜ ball (0 : ℂ) 1) (hg : ∀ z : ball (0 : ℂ) 1, π (g z) = π z)
    (hgΓ : ∀ s, Γ (s + 1) = g (Γ s)) (z : ball (0 : ℂ) 1) : g z ≠ z := by
  intro hz
  have hid : ∀ w, g w = w := hπ.deck_free g hg z hz
  have hp : Function.Periodic Γ 1 := fun s => by rw [hgΓ, hid]
  -- descend `t ↦ Γ(t/2π)` along `Circle.exp`
  have hq : Topology.IsQuotientMap Circle.exp :=
    Circle.isCoveringMap_exp.isQuotientMap (fun c => ⟨_, Circle.exp_arg c⟩)
  let Γ' : C(ℝ, ball (0 : ℂ) 1) := ⟨fun t => Γ (t / (2 * Real.pi)), by fun_prop⟩
  have hfac : Function.FactorsThrough Γ' Circle.exp := fun a b hab => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hab
    show Γ (a / (2 * Real.pi)) = Γ (b / (2 * Real.pi))
    have : a / (2 * Real.pi) = b / (2 * Real.pi) + m := by
      rw [hm]; field_simp
    rw [this]; simpa using (hp.int_mul m) (b / (2 * Real.pi))
  let Γbar := hq.lift Γ' hfac
  have hΓbar : ∀ t, Γbar (Circle.exp t) = Γ (t / (2 * Real.pi)) := fun t =>
    DFunLike.congr_fun (hq.lift_comp Γ' hfac) t
  let P : C(ball (0 : ℂ) 1, (Aᶜ : Set X)) :=
    ⟨fun w => ⟨π w, hπ.not_mem _ (mem_ball_zero_iff.1 w.2)⟩,
      (continuousOn_iff_continuous_domRestrict.1 hπ.continuousOn_ball).subtype_mk _⟩
  have heq : P.comp Γbar = γ := by
    ext c
    obtain ⟨t, rfl⟩ : ∃ t, Circle.exp t = c := ⟨_, Circle.exp_arg c⟩
    show π (Γbar (Circle.exp t)) = _
    rw [hΓbar, hΓ]
    congr 3
    field_simp
  have : ContractibleSpace (ball (0 : ℂ) 1) :=
    (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, mem_ball_self one_pos⟩
  have hn : (P.comp Γbar).Nullhomotopic := by
    simpa using ((id_nullhomotopic (ball (0 : ℂ) 1)).comp_left Γbar).comp_right P
  rw [heq] at hn
  obtain ⟨y, hy⟩ := hn
  exact hess y hy

/-- **Normal form of the deck element of an essential loop.** An essential loop `γ` has a periodic
lift `Γ` (period `1` in the parameter `s`, `γ` evaluated at `e^{2πis}`) whose deck element `G` is
conjugate, by a conformal map `M` of the disc onto the upper half-plane, to a dilation
`z ↦ kz` (`k > 0`, `k ≠ 1`) or to a translation `z ↦ z + t` (`t ≠ 0`). -/
theorem exists_halfPlane_normal_form (γ : C(Circle, (Aᶜ : Set X))) (hess : IsEssentialLoop γ)
    (w₀ : ball (0 : ℂ) 1) (hw₀ : π w₀ = γ 1) :
    ∃ Γ : C(ℝ, ball (0 : ℂ) 1), Γ 0 = w₀ ∧ (∀ s, π (Γ s) = γ (Circle.exp (2 * Real.pi * s))) ∧
      ∃ G : ℂ → ℂ, IsDiskAutPlus G ∧ (∀ z : ℂ, ‖z‖ < 1 → π (G z) = π z) ∧
        (∀ s, (Γ (s + 1) : ℂ) = G (Γ s)) ∧
        ∃ M : ℂ → ℂ, (∀ z : ℂ, ‖z‖ < 1 → DifferentiableAt ℂ M z) ∧ InjOn M (ball 0 1) ∧
          M '' ball 0 1 = upperHalf' ∧
          (∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∃ x : ℝ, ∀ z, M z = cayleyAt ζ z - x) ∧
          ((∃ k : ℝ, 0 < k ∧ k ≠ 1 ∧ ∀ z : ℂ, ‖z‖ < 1 → M (G z) = k * M z) ∨
            (∃ t : ℝ, t ≠ 0 ∧ ∀ z : ℂ, ‖z‖ < 1 → M (G z) = M z + t)) := by
  let γR : C(ℝ, (Aᶜ : Set X)) := γ.comp ⟨fun s => Circle.exp (2 * Real.pi * s), by fun_prop⟩
  have hper : ∀ s, γR (s + 1) = γR s := fun s => by
    show γ (Circle.exp _) = γ (Circle.exp _)
    rw [mul_add, mul_one, Circle.exp_add_two_pi]
  obtain ⟨Γ, hΓ0, hΓ, g, hg, hgΓ, G, hG, hgG⟩ :=
    hπ.exists_periodic_lift γR hper w₀ (by simp [γR, hw₀])
  have hfree : ∀ z : ℂ, ‖z‖ < 1 → G z ≠ z := fun z hz h => by
    refine hπ.deck_ne_of_essential γ hess Γ hΓ g hg hgΓ ⟨z, mem_ball_zero_iff.2 hz⟩ ?_
    exact Subtype.ext ((hgG _).trans h)
  obtain ⟨M, hMd, hMi, hMim, hMf, hM⟩ := exists_halfPlane_conj hG hfree
  refine ⟨Γ, hΓ0, hΓ, G, hG, fun z hz => ?_, fun s => by rw [hgΓ, hgG], M, hMd, hMi, hMim, hMf, hM⟩
  have := hg ⟨z, mem_ball_zero_iff.2 hz⟩
  rwa [hgG] at this

end MS.IsHoloDiscCover

end Thurston
