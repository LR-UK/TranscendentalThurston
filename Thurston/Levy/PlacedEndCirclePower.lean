module

public import Thurston.Levy.PlacedEndCircle
public import Thurston.Levy.PowerCircleInjectivity

@[expose] public section

/-! # The power projection between the circles in two placed cuts -/

open Set Function Metric Topology TauCeti
open scoped ContDiff Manifold
noncomputable section
namespace Thurston

/-- The end circle itself is injective in the larger cut. -/
theorem placedEndCircle_injective
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    (D : PuncturedEndAtlas X) (t r : D.Index → ℝ) (ht : ∀ i, 0 < t i)
    (htr : ∀ i, t i < r i) (hr : ∀ i, r i < 1) (i : D.Index) :
    Injective (placedEndCircle D t r ht htr hr i) := by
  intro z w h
  exact puncturedCapCircle_injective ((ht i).trans (htr i)) (hr i)
    ((D.embedding i).injective (congrArg Subtype.val h))

/-- Commuting placed cuts carry an adjacent reference cap power to the
same power relation for the actual boundary circles. -/
theorem placedEndCircle_power
    {X Y U V : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace ℂ X] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ) ω X] [IsManifold 𝓘(ℂ) ω Y]
    [TopologicalSpace U] [TopologicalSpace V]
    (D : PuncturedEndAtlas X) (E : PuncturedEndAtlas Y)
    (t r : D.Index → ℝ) (ht : ∀ i, 0 < t i) (htr : ∀ i, t i < r i) (hr : ∀ i, r i < 1)
    (s v : E.Index → ℝ) (hs : ∀ i, 0 < s i) (hsv : ∀ i, s i < v i) (hv : ∀ i, v i < 1)
    (i : D.Index) (j : E.Index) (p : Y → X) {d : ℕ} (hd : 0 < d) (hR : v j ^ d = r i)
    (hPow : ∀ z, p (E.cap j z) = D.cap i (puncturedDiscPow hd.ne' z)) :
    let K := (⋃ j, D.cap j '' {z | ‖(z : ℂ)‖ < t j})ᶜ
    let L := (⋃ j, E.cap j '' {z | ‖(z : ℂ)‖ < s j})ᶜ
    ∀ (P : L → K) (hP : ∀ x : L, (P x : X) = p x)
      (F : C(K, U)) (G : C(L, V)) (q : V → U) (hQ : ∀ x : L, q (G x) = F (P x))
      (z : Circle),
      q ((G.comp (placedEndCircle E s v hs hsv hv j)) z) =
        (F.comp (placedEndCircle D t r ht htr hr i)) (circlePower (d : ℤ) z) := by
  intro K L P hP F G q hQ z
  change q (G (placedEndCircle E s v hs hsv hv j z)) = _
  rw [hQ]
  apply congrArg F
  apply Subtype.ext
  rw [hP]
  change p (E.cap j (puncturedCapCircle ((hs j).trans (hsv j)) (hv j) z)) =
    D.cap i (puncturedCapCircle ((ht i).trans (htr i)) (hr i) (circlePower (d : ℤ) z))
  rw [hPow, puncturedDiscPow_puncturedCapCircle ((ht i).trans (htr i)) (hr i)
    ((hs j).trans (hsv j)) (hv j) hd hR]

end Thurston
