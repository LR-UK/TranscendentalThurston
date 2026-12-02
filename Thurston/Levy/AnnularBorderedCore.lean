module

public import Thurston.Levy.BorderedQuadraticIndex
public import Thurston.Topology.EmbeddedRoundBand

@[expose] public section

/-! # A collared bordered core inside a conformal annulus -/

open Set Metric Function Filter Topology LiZhongQC
open scoped Manifold ContDiff

noncomputable section
namespace Thurston
namespace ConfAnnulus

universe u

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] {A : Finset X}
  (C : ConfAnnulus (puncturedOpens A))

/-- The underlying ambient map for a conformal annulus in a marked surface. -/
def intoSurface (z : ℂ) : X := (C.e z : X)

theorem continuousOn_intoSurface : ContinuousOn C.intoSurface C.dom :=
  continuous_subtype_val.comp_continuousOn C.continuousOn_e

theorem injOn_intoSurface : InjOn C.intoSurface C.dom :=
  Subtype.val_injective.comp_injOn C.inj

theorem isOpen_intoSurface_image {U : Set ℂ} (hU : IsOpen U) (hUC : U ⊆ C.dom) :
    IsOpen (C.intoSurface '' U) :=
  hU.image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ)
    (C.continuousOn_intoSurface.mono hUC) (C.injOn_intoSurface.mono hUC) rfl

/-- The ambient image of any radial loop is the image of the
corresponding round circle. -/
theorem range_intoSurface_radialLoop {r : ℝ} (hr : C.r₁ < r ∧ r < C.r₂) :
    range (fun z => (C.radialLoop r hr z : X)) = C.intoSurface '' sphere 0 r := by
  rw [sphere_zero_eq_range_mul_circle (C.pos.trans hr.1), ← Set.range_comp]
  rfl

/-- The closed band between two radii in an embedded conformal annulus. -/
def closedBand (r R : ℝ) : Set X :=
  C.intoSurface '' {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ R}

theorem closedBand_radial_subset {r R : ℝ} {s t : ℝ} (hs : s < r) (ht : R < t) :
    {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ R} ⊆ annulus s t :=
  fun _ hz => ⟨hs.trans_le hz.1, hz.2.trans_lt ht⟩

/-- The two boundary loops in the orientation with the exterior
on the inner side of their respective collar coordinates. -/
def closedBandBoundary {r R : ℝ} (hr : C.r₁ < r) (h : r < R) (hR : R < C.r₂)
    (i : ULift.{u} Bool) : C(Circle, puncturedOpens A) :=
  if i.down then reverseLoop (C.radialLoop R ⟨hr.trans h, hR⟩)
  else C.radialLoop r ⟨hr, h.trans hR⟩

theorem range_intoSurface_closedBandBoundary {r R : ℝ}
    (hr : C.r₁ < r) (h : r < R) (hR : R < C.r₂) (i : ULift.{u} Bool) :
    range (fun z => (C.closedBandBoundary hr h hR i z : X)) =
      C.intoSurface '' sphere 0 (if i.down then R else r) := by
  cases i with
  | up b =>
    cases b
    · exact C.range_intoSurface_radialLoop ⟨hr, h.trans hR⟩
    · change _ = C.intoSurface '' sphere 0 R
      rw [← C.range_intoSurface_radialLoop ⟨hr.trans h, hR⟩]
      change range ((fun z => (C.radialLoop R ⟨hr.trans h, hR⟩ z : X)) ∘ Inv.inv) = _
      exact (inv_involutive.surjective : Surjective (Inv.inv : Circle → Circle)).range_comp _

/-- A radial band in a conformal annulus supplies a compact collared
core for the bordered quadratic index formula. -/
def closedBandCore {r R : ℝ} (hr : C.r₁ < r) (h : r < R) (hR : R < C.r₂) :
    CollaredBorderedCore (I := ULift.{u} Bool) A (C.closedBand r R) := by
  have hB := closedBand_radial_subset hr hR
  have hG : IsClosed (C.closedBand r R) ∧
      interior (C.closedBand r R) = C.intoSurface '' annulus r R ∧
      C.closedBand r R = closure (interior (C.closedBand r R)) ∧
      frontier (C.closedBand r R) = C.intoSurface '' sphere 0 r ∪ C.intoSurface '' sphere 0 R :=
    embedded_round_band_geometry (C.pos.trans hr) h
      (C.continuousOn_intoSurface.mono hB) (C.injOn_intoSurface.mono hB)
  have hA : annulus r R ⊆ C.dom := annulus_subset_annulus hr.le hR.le
  have hLoop {ρ : ℝ} (hρ : C.r₁ < ρ ∧ ρ < C.r₂) : Injective (C.radialLoop ρ hρ) := by
    intro s t he
    apply Subtype.ext
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (C.pos.trans hρ.1).ne')
      (C.inj (C.mem_dom_of_norm hρ s) (C.mem_dom_of_norm hρ t) he)
  refine ⟨hG.1, ?_, hG.2.2.1.le, ?_, C.closedBandBoundary hr h hR, ?_, ?_, ?_, ?_⟩
  · rw [hG.2.1]
    exact (isPathConnected_round_annulus (C.pos.trans hr) h).image' (C.continuousOn_intoSurface.mono hA)
  · rintro _ ⟨z, -, rfl⟩
    exact (C.e z).2
  · rintro ⟨b⟩
    cases b
    · exact hLoop ⟨hr, h.trans hR⟩
    · exact (hLoop ⟨hr.trans h, hR⟩).comp inv_injective
  · rw [hG.2.2.2]
    ext x
    simp only [Set.mem_union, Set.mem_iUnion, C.range_intoSurface_closedBandBoundary hr h hR]
    constructor
    · rintro (hx | hx)
      · exact ⟨ULift.up false, hx⟩
      · exact ⟨ULift.up true, hx⟩
    · rintro ⟨⟨b⟩, hb⟩
      cases b
      · exact Or.inl hb
      · exact Or.inr hb
  · intro i j hij
    rw [C.range_intoSurface_closedBandBoundary hr h hR, C.range_intoSurface_closedBandBoundary hr h hR,
      disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, he⟩
    have hRad (i : ULift.{u} Bool) : C.r₁ < (if i.down then R else r) ∧
        (if i.down then R else r) < C.r₂ := by
      split
      · exact ⟨hr.trans h, hR⟩
      · exact ⟨hr, h.trans hR⟩
    have hw' := mem_sphere_zero_iff_norm.mp hw
    have hz' := mem_sphere_zero_iff_norm.mp hz
    have hez : z ∈ C.dom := by
      change C.r₁ < ‖z‖ ∧ ‖z‖ < C.r₂
      rw [hz']
      exact hRad i
    have hew : w ∈ C.dom := by
      change C.r₁ < ‖w‖ ∧ ‖w‖ < C.r₂
      rw [hw']
      exact hRad j
    have heq := C.injOn_intoSurface hew hez he
    apply hij
    cases i with
    | up i =>
      cases j with
      | up j =>
        cases i <;> cases j
        · rfl
        · exact (h.ne (hz'.symm.trans (heq ▸ hw'))).elim
        · exact (h.ne (hw'.symm.trans (heq.symm ▸ hz'))).elim
        · rfl
  · intro i x hx
    rw [C.range_intoSurface_closedBandBoundary hr h hR] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    let W := if i.down then annulus r C.r₂ else annulus C.r₁ R
    let V := if i.down then annulus R C.r₂ else annulus C.r₁ r
    have hW : IsOpen W := by unfold W; split <;> exact isOpen_annulus _ _
    have hWC : W ⊆ C.dom := by
      unfold W
      split
      · exact annulus_subset_annulus hr.le le_rfl
      · exact annulus_subset_annulus le_rfl hR.le
    have hzW : z ∈ W := by
      have hz' := mem_sphere_zero_iff_norm.mp hz
      change _ at hz'
      by_cases hi : i.down <;> simp [W, hi, annulus, hz', h, hr, hR]
    have hVD : C.intoSurface '' W \ C.closedBand r R = C.intoSurface '' V := by
      ext x
      constructor
      · rintro ⟨⟨w, hw, rfl⟩, hout⟩
        refine ⟨w, ?_, rfl⟩
        have hNot : ¬(r ≤ ‖w‖ ∧ ‖w‖ ≤ R) := fun hwB => hout ⟨w, hwB, rfl⟩
        by_cases hi : i.down
        · have hw' : r < ‖w‖ ∧ ‖w‖ < C.r₂ := by simpa [W, hi, annulus] using hw
          simpa [V, hi, annulus] using And.intro (lt_of_not_ge fun hh => hNot ⟨hw'.1.le, hh⟩) hw'.2
        · have hw' : C.r₁ < ‖w‖ ∧ ‖w‖ < R := by simpa [W, hi, annulus] using hw
          simpa [V, hi, annulus] using And.intro hw'.1 (lt_of_not_ge fun hh => hNot ⟨hh, hw'.2.le⟩)
      · rintro ⟨w, hw, rfl⟩
        have hwW : w ∈ W := by
          have hVW : V ⊆ W := by
            by_cases hi : i.down
            · simpa [V, W, hi] using annulus_subset_annulus h.le (le_refl C.r₂)
            · simpa [V, W, hi] using annulus_subset_annulus (le_refl C.r₁) h.le
          exact hVW hw
        refine ⟨⟨w, hwW, rfl⟩, ?_⟩
        rintro ⟨w', hw', he⟩
        have heq := C.injOn_intoSurface (hB hw') (hWC hwW) he
        subst w'
        by_cases hi : i.down
        · have hww : w ∈ annulus R C.r₂ := by simpa [V, hi] using hw
          exact hww.1.not_ge hw'.2
        · have hww : w ∈ annulus C.r₁ r := by simpa [V, hi] using hw
          exact hww.2.not_ge hw'.1
    refine ⟨C.intoSurface '' W, (C.isOpen_intoSurface_image hW hWC).mem_nhds
      (mem_image_of_mem _ hzW), ?_⟩
    rw [hVD]
    by_cases hi : i.down
    · simpa [V, hi] using (isPathConnected_round_annulus (C.pos.trans (hr.trans h)) hR).isConnected.isPreconnected.image
        C.intoSurface (C.continuousOn_intoSurface.mono (annulus_subset_annulus (hr.trans h).le le_rfl))
    · simpa [V, hi] using (isPathConnected_round_annulus C.pos hr).isConnected.isPreconnected.image
        C.intoSurface (C.continuousOn_intoSurface.mono (annulus_subset_annulus le_rfl (h.trans hR).le))

end ConfAnnulus
end Thurston

