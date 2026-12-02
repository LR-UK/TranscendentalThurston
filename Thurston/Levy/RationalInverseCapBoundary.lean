module

public import Thurston.Levy.RationalMarkedCapContradiction
public import Thurston.PartialMap.ClosedLiftHomotopy

@[expose] public section

/-! # The boundary of an actual inverse disc is a degree-one circle lift -/

open Set Function Metric Topology
noncomputable section
namespace Thurston

/-- Restrict the filled inverse to the target cap circle. Both circles lie
in the appropriate regular spaces, and the projection is the original
parametrised circle with degree one. -/
theorem exists_degree_one_circle_lift_of_marked_inverse_cap
    {S : Type*} [TopologicalSpace S] {A : Finset S} (D : CentredMarkedCap A)
    (f : S → S) (g : C(↥(ball (0 : ℂ) D.radius), S))
    (hg : ∀ z, f (g z) = D.chart.symm z) :
    let V := (A : Set S)ᶜ
    let p : (f ⁻¹' V) → V := V.restrictPreimage f
    ∃ (β : C(Circle, V)) (L : ClosedCircleLift p β), Injective β ∧ L.degree = 1 ∧
      ∀ z : Circle, (β z : S) = D.chart.symm (z : ℂ) ∧
        ((L.loop z : f ⁻¹' V) : S) =
          g ⟨z, mem_ball_zero_iff.2 ((Circle.norm_coe z).symm ▸ D.one_lt_radius)⟩ := by
  intro V p
  let U := ball (0 : ℂ) D.radius
  have hR (z : Circle) : (z : ℂ) ∈ U :=
    mem_ball_zero_iff.2 ((Circle.norm_coe z).symm ▸ D.one_lt_radius)
  let ι : C(Circle, U) := ⟨fun z => ⟨z, hR z⟩, continuous_subtype_val.subtype_mk hR⟩
  have hTarget (z : Circle) : (z : ℂ) ∈ D.chart.target := D.ball_subset_target (hR z)
  have hV (z : Circle) : D.chart.symm (z : ℂ) ∈ V :=
    D.marked_subset_centre ⟨z, ⟨hR z, Circle.coe_ne_zero z⟩, rfl⟩
  have hβ : Continuous (fun z : Circle => D.chart.symm (z : ℂ)) :=
    continuous_iff_continuousAt.2 fun z =>
      (D.chart.continuousAt_symm (hTarget z)).comp continuous_subtype_val.continuousAt
  let β : C(Circle, V) := ⟨fun z => ⟨D.chart.symm (z : ℂ), hV z⟩, hβ.subtype_mk hV⟩
  have hG (z : Circle) : g (ι z) ∈ f ⁻¹' V := by
    change f (g (ι z)) ∈ V
    rw [hg]
    exact hV z
  let a : C(Circle, f ⁻¹' V) :=
    ⟨fun z => ⟨g (ι z), hG z⟩, (g.continuous.comp ι.continuous).subtype_mk hG⟩
  have hBi : Injective β := by
    intro z w he
    exact Subtype.ext (D.chart.symm.injOn (hTarget z) (hTarget w) (congrArg Subtype.val he))
  have hgI : Injective g := by
    intro z w he
    apply Subtype.ext
    apply D.chart.symm.injOn (D.ball_subset_target z.2) (D.ball_subset_target w.2)
    exact (hg z).symm.trans ((congrArg f he).trans (hg w))
  have hai : Injective a := by
    intro z w he
    have he' : ι z = ι w := hgI (congrArg Subtype.val he)
    exact Subtype.ext (congrArg (fun y : U => (y : ℂ)) he')
  have haP (z : Circle) : p (a z) = β (circlePower (1 : ℤ) z) := by
    have hPower : circlePower (1 : ℤ) z = z := by
      change z ^ (1 : ℤ) = z
      exact zpow_one z
    rw [hPower]
    exact Subtype.ext (hg (ι z))
  exact ⟨β, ⟨a, hai, 1, Nat.one_pos, haP⟩, hBi, rfl, fun _ => ⟨rfl, rfl⟩⟩

end Thurston