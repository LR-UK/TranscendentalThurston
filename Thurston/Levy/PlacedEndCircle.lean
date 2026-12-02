module

public import Thurston.Levy.PuncturedCoreCollar
public import Thurston.Levy.PuncturedEndAtlas
public import Thurston.Levy.PuncturedCapCircle
public import Thurston.Topology.AnnulusNearCore

@[expose] public section

/-! # The actual cap circles cut out by compact placements -/

open Set Function Metric Topology TauCeti
open scoped ContDiff Manifold
noncomputable section
namespace Thurston

/-- The boundary loop of a cut placed using the larger compact core. -/
def placedEndCircle
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    (D : PuncturedEndAtlas X) (t r : D.Index → ℝ) (ht : ∀ i, 0 < t i)
    (htr : ∀ i, t i < r i) (hr : ∀ i, r i < 1) (i : D.Index) :
    let L := (⋃ j, D.cap j '' {z | ‖(z : ℂ)‖ < t j})ᶜ
    C(Circle, L) := by
  intro L
  let : Finite D.Index := D.index_finite
  let : T2Space (PunctureFilling D.cap) := D.hausdorff_filling
  let c := puncturedCapCircle ((ht i).trans (htr i)) (hr i)
  have hc (z : Circle) : D.cap i (c z) ∈ L :=
    interior_subset (punctured_core_subset_interior_of_smaller_radii D.cap D.embedding D.disjoint ht hr htr
      (puncturedCapCircle_mem_core D.cap (fun j => (D.embedding j).injective) D.disjoint r
        (fun j => (ht j).trans (htr j)) hr i z))
  exact ⟨fun z => ⟨D.cap i (c z), hc z⟩, ((D.embedding i).continuous.comp c.continuous).subtype_mk hc⟩

/-- Comparing the chart parametrization with the compact placement
gives the very same boundary loop and a simple curve. -/
theorem placedEndCircle_chart_eq
    {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [TopologicalSpace Y]
    (D : PuncturedEndAtlas X) (t r : D.Index → ℝ) (ht : ∀ i, 0 < t i)
    (htr : ∀ i, t i < r i) (hr : ∀ i, r i < 1) (i : D.Index) :
    let L := (⋃ j, D.cap j '' {z | ‖(z : ℂ)‖ < t j})ᶜ
    let a := placedEndCircle D t r ht htr hr i
    let f := (puncturedEndChart D.cap D.embedding i).symm
    ∀ (F : C(L, Y)) (g : ℂ → Y) {U : Set ℂ} (hU : sphere (0 : ℂ) (r i) ⊆ U)
      (hD : MapsTo f U L) (hF : ∀ z (hz : z ∈ U), g z = F ⟨f z, hD hz⟩),
      (∀ z : Circle, (F.comp a) z = g ((r i : ℂ) * (z : ℂ))) ∧
        range (F.comp a) = g '' sphere (0 : ℂ) (r i) ∧
        (Injective F → Injective (F.comp a)) := by
  intro L a f F g U hU hD hF
  have hp : 0 < r i := (ht i).trans (htr i)
  have hS (z : Circle) : (r i : ℂ) * (z : ℂ) ∈ sphere (0 : ℂ) (r i) := by
    rw [← range_complex_mul_circle hp]
    exact mem_range_self z
  have hEq (z : Circle) : (F.comp a) z = g ((r i : ℂ) * (z : ℂ)) := by
    rw [hF _ (hU (hS z))]
    apply congrArg F
    apply Subtype.ext
    exact (puncturedEndChart_symm D.cap D.embedding i (puncturedCapCircle hp (hr i) z)).symm
  refine ⟨hEq, ?_, fun h => h.comp ?_⟩
  · rw [← range_complex_mul_circle hp, ← range_comp]
    exact congrArg range (funext hEq)
  · intro z w h
    exact puncturedCapCircle_injective hp (hr i) ((D.embedding i).injective (congrArg Subtype.val h))

end Thurston
