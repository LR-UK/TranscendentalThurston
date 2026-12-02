module

public import Thurston.Levy.RationalWholeCoreBoundary
public import Thurston.Levy.RationalInverseCapRegion

@[expose] public section

/-! # Identifying the region of a degree-one cap among the placed upper ends -/

open Set Function Metric Topology TauCeti

noncomputable section
namespace Thurston

/-- The unramified inverse of an outward cap is an actual
complementary component. Its only boundary is one of the placed
upper circles, and this circle has lift degree one. -/
theorem exists_placed_degree_one_inverse_region
    {S I : Type*} [TopologicalSpace S] [T2Space S] {A : Finset S}
    (D : CentredMarkedCap A) {f : S → S} {m : ℕ} {e : S → ℕ}
    (hlocal : ∀ y, IsLocalPowerAt f y (e y))
    (hCov : IsCoveringMapOn (f^[m]) ((A : Set S)ᶜ))
    (g : C(↥(ball (0 : ℂ) D.radius), S))
    (hg : ∀ z, f^[m] (g z) = D.chart.symm z)
    (hu : UnramifiedAlong f e m (g ⟨0, mem_ball_self (zero_lt_one.trans D.one_lt_radius)⟩))
    (K K' : Set S) (hOut : Disjoint D.disc K)
    (hMap : MapsTo (f^[m]) K' K)
    {β : C(Circle, ↥((A : Set S)ᶜ))} (hβ : Injective β)
    (hβRange : range (fun t => (β t : S)) = D.chart.symm '' sphere (0 : ℂ) 1)
    (upper : I → ClosedCircleLift (((A : Set S)ᶜ).restrictPreimage (f^[m])) β)
    (hAll : (((A : Set S)ᶜ).restrictPreimage (f^[m])) ⁻¹' range β ⊆ ⋃ i, range (upper i).loop)
    (hFront : ∀ i, range (fun t => ((upper i).loop t : S)) ⊆ K') :
    ∃ i, (upper i).degree = 1 ∧
      frontier (D.inverseDisc g) = range (fun t => ((upper i).loop t : S)) ∧
      connectedComponentIn K'ᶜ (g ⟨0, mem_ball_self (zero_lt_one.trans D.one_lt_radius)⟩) =
        D.inverseDisc g := by
  let F := f^[m]
  let V := (A : Set S)ᶜ
  let p : (F ⁻¹' V) → V := V.restrictPreimage F
  let z₀ : ball (0 : ℂ) D.radius := ⟨0, mem_ball_self (zero_lt_one.trans D.one_lt_radius)⟩
  obtain ⟨β', L, hβ', hDegree, hL⟩ := exists_degree_one_circle_lift_of_marked_inverse_cap D F g hg
  have hBase : range β' = range β := by
    apply (image_injective.mpr Subtype.val_injective)
    rw [← range_comp, ← range_comp]
    change (range fun t => (β' t : S)) = range (fun t => (β t : S))
    rw [hβRange]
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t, t.2, (hL t).1.symm⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, (hL ⟨z, hz⟩).1⟩
  have hp : IsCoveringMap p := hCov.isCoveringMap_restrictPreimage
  obtain ⟨i, hi, hiRange⟩ :=
    exists_degree_one_boundary_of_full_preimage hp hβ hβ' hBase L hDegree upper hAll
  obtain ⟨hOpen, hFr⟩ := inverseDisc_open_and_frontier_of_unramifiedAlong D hlocal hCov g hg hu
  have hFrL : frontier (D.inverseDisc g) = range (fun t => (L.loop t : S)) := by
    rw [hFr]
    ext x
    constructor
    · rintro ⟨z, hz, hx⟩
      exact ⟨⟨z, hz⟩, (hL ⟨z, hz⟩).2.trans hx⟩
    · rintro ⟨t, rfl⟩
      have ht : (t : ℂ) ∈ ball (0 : ℂ) D.radius := sphere_subset_ball D.one_lt_radius t.2
      exact ⟨⟨t, ht⟩, t.2, (hL t).2.symm⟩
  have hFr' : frontier (D.inverseDisc g) = range (fun t => ((upper i).loop t : S)) := by
    rw [hFrL]
    change range ((Subtype.val : (F ⁻¹' V) → S) ∘ L.loop) = range (Subtype.val ∘ (upper i).loop)
    rw [range_comp, range_comp, hiRange]
  have hOut' : Disjoint (D.inverseDisc g) K' := by
    apply Set.disjoint_left.2
    rintro _ ⟨z, hz, rfl⟩ hy
    apply Set.disjoint_left.1 hOut _ (hMap hy)
    exact ⟨z, hz, (hg z).symm⟩
  have hz : g z₀ ∈ D.inverseDisc g := ⟨z₀, mem_ball_self one_pos, rfl⟩
  exact ⟨i, hi, hFr', connectedComponentIn_eq_inverseDisc D g hOpen hOut' (hFr'.symm ▸ hFront i) hz⟩

end Thurston
