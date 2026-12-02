module

public import Thurston.Levy.PuncturedCapCircle
public import Thurston.Levy.StableCapAnnulusModulus
public import Thurston.Obstruction.AnnularLiftBound

@[expose] public section

/-! # Closed marked cap lifts and their large annuli on the actual surfaces -/

open Set Function Metric Topology TauCeti LiZhongQC
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Thurston

local notation "𝔻*" => Set.Elem (ball (0 : ℂ) 1 \ {0})

/-- Commuting compact placements carry the limit power-circle
projection to an actual simple closed lift of the same degree. -/
theorem exists_closedCircleLift_of_compact_cap_placements
    {U V X Y : Type*} [TopologicalSpace U] [TopologicalSpace V]
    [TopologicalSpace X] [TopologicalSpace Y]
    {K : Set U} {L : Set V} {p : Y → X}
    (P : L → K) (Ju : C(K, X)) (Jv : C(L, Y)) (hJv : Injective Jv)
    (hComm : ∀ x : L, p (Jv x) = Ju (P x))
    (a : C(𝔻*, U)) (b : C(𝔻*, V)) (hb : Injective b)
    {r s : ℝ} {d : ℕ} (hr : 0 < r) (hr₁ : r < 1) (hs : 0 < s) (hs₁ : s < 1)
    (hd : 0 < d) (hPow : s ^ d = r)
    (haK : ∀ z, a (puncturedCapCircle hr hr₁ z) ∈ K)
    (hbL : ∀ z, b (puncturedCapCircle hs hs₁ z) ∈ L)
    (hPower : ∀ z, (P ⟨b (puncturedCapCircle hs hs₁ z), hbL z⟩ : U) =
      a (puncturedDiscPow hd.ne' (puncturedCapCircle hs hs₁ z))) :
    let α : C(Circle, K) := ⟨fun z => ⟨a (puncturedCapCircle hr hr₁ z), haK z⟩,
      (a.continuous.comp (puncturedCapCircle hr hr₁).continuous).subtype_mk haK⟩
    let β : C(Circle, L) := ⟨fun z => ⟨b (puncturedCapCircle hs hs₁ z), hbL z⟩,
      (b.continuous.comp (puncturedCapCircle hs hs₁).continuous).subtype_mk hbL⟩
    ∃ G : ClosedCircleLift p (Ju.comp α), G.loop = Jv.comp β ∧ G.degree = d := by
  intro α β
  have hi : Injective (Jv.comp β) := by
    apply hJv.comp
    intro z w h
    exact puncturedCapCircle_injective hs hs₁ (hb (congrArg Subtype.val h))
  have h : ∀ z, p ((Jv.comp β) z) = (Ju.comp α) (circlePower (d : ℤ) z) := by
    intro z
    change p (Jv (β z)) = Ju (α (circlePower (d : ℤ) z))
    rw [hComm]
    apply congrArg Ju
    apply Subtype.ext
    exact (hPower z).trans (congrArg a (puncturedDiscPow_puncturedCapCircle hr hr₁ hs hs₁ hd hPow z))
  exact ⟨ClosedCircleLift.of_cap_power p (Ju.comp α) (Jv.comp β) hi hd h, rfl, rfl⟩

/-- An annulus whose core is homotopic to the cap circle gives the
same lower modulus bound for the placed cap's actual closed lift. -/
theorem closed_cap_lift_modulus_ge_of_target_homotopy
    {Y X Z : Type*}
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [TopologicalSpace Z] [ChartedSpace ℂ Z]
    {p : Y → X} (hp : IsCoveringMap p)
    (hpd : ∀ y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) p y)
    (J : C(Y, Z)) (hJ : Injective J) (hJh : ∀ y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) J y)
    (D : ConfAnnulus X) {β : C(Circle, X)} (hβ : β.Homotopic D.core)
    (L : ClosedCircleLift p β) {α : C(Circle, Z)}
    (hCls : UnorientedHomotopic (J.comp L.loop) α) :
    D.mod * ((L.degree : ℕ) : ℝ≥0∞)⁻¹ ≤ curveMod α := by
  obtain ⟨H⟩ := hβ
  obtain ⟨L', F, hD, -⟩ := L.exists_transport hp H D.core_injective
  have hJ' : (J.comp L.loop).Homotopic (J.comp L'.loop) :=
    (ContinuousMap.Homotopic.refl J).comp ⟨F⟩
  have hCls' := UnorientedHomotopic.trans (Or.inl hJ'.symm) hCls
  have h := closed_cap_lift_modulus_ge hp hpd J hJ hJh D L' hCls'
  rwa [hD] at h

end Thurston
