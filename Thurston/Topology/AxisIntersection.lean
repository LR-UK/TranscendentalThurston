module

public import Thurston.Topology.KleinChord
public import Thurston.Topology.CircleChordOrder
public import Thurston.Topology.LiftAlternatingEnds
public import Thurston.PartialMap.LiftIntersection

@[expose] public section

/-! # An intersection of axes persists under free homotopy -/

open Set Metric Complex Topology unitInterval

namespace Thurston

private theorem lifts_intersect_of_crossing_chords
    (Γ Δ : C(ℝ, ball (0 : ℂ) 1)) (a b c d : Circle)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hdc : d ≠ c)
    {z : ℂ} (hAC : z ∈ openSegment ℝ (a : ℂ) (c : ℂ))
    (hBD : z ∈ openSegment ℝ (b : ℂ) (d : ℂ))
    (p : Path (a : ℂ) (c : ℂ)) (q : Path (b : ℂ) (d : ℂ))
    (hp : ∀ t : I, t ≠ 0 → t ≠ 1 → ∃ s : ℝ, p t = (Γ s : ℂ))
    (hq : ∀ t : I, t ≠ 0 → t ≠ 1 → ∃ s : ℝ, q t = (Δ s : ℂ)) :
    ∃ s t : ℝ, Γ s = Δ t := by
  obtain ⟨A, B, C, D, hAB, hBC, hCD, hDA, ha, hc, hrev⟩ :=
    exists_alternating_angles_of_openSegment_intersection a b c d hab hac had hbc hdc hAC hBD
  have hcoe {θ : ℝ} {x : Circle} (he : Circle.exp θ = x) :
      Complex.exp (θ * Complex.I) = (x : ℂ) :=
    (Circle.coe_exp θ).symm.trans (congrArg Subtype.val he)
  let P := p.cast (hcoe ha) (hcoe hc)
  have hP (t : I) (ht₀ : t ≠ 0) (ht₁ : t ≠ 1) : ∃ s : ℝ, P t = (Γ s : ℂ) :=
    hp t ht₀ ht₁
  rcases hrev with ⟨hb, hd⟩ | ⟨hd, hb⟩
  · let Q := q.cast (hcoe hb) (hcoe hd)
    exact lifts_intersect_of_alternating_ends Γ Δ hAB hBC hCD hDA P Q hP hq
  · let Q := q.symm.cast (hcoe hd) (hcoe hb)
    have hQ (t : I) (ht₀ : t ≠ 0) (ht₁ : t ≠ 1) : ∃ s : ℝ, Q t = (Δ s : ℂ) := by
      have h₀ : unitInterval.symm t ≠ 0 := fun he => ht₁ (by
        simpa using congrArg unitInterval.symm he)
      have h₁ : unitInterval.symm t ≠ 1 := fun he => ht₀ (by
        simpa using congrArg unitInterval.symm he)
      exact hq _ h₀ h₁
    exact lifts_intersect_of_alternating_ends Γ Δ hAB hBC hCD hDA P Q hP hQ

/-- If two axes cross and have four distinct endpoints, any two
lifted curves joining those endpoint pairs meet in the open disc. -/
theorem lifts_intersect_of_cayley_axis_crossing
    (Γ Δ : C(ℝ, ball (0 : ℂ) 1))
    {ζ ξ : ℂ} (hζ : ‖ζ‖ = 1) (hξ : ‖ξ‖ = 1) {x y : ℝ} {z : ℂ} (hz : ‖z‖ < 1)
    (hx : (cayleyAt ζ z).re = x) (hy : (cayleyAt ξ z).re = y)
    (hll : cayleyLow ζ x ≠ cayleyLow ξ y) (hlu : cayleyLow ζ x ≠ ξ)
    (hul : ζ ≠ cayleyLow ξ y) (huu : ζ ≠ ξ)
    (q : Path (cayleyLow ζ x) ζ) (r : Path (cayleyLow ξ y) ξ)
    (hq : ∀ t : I, t ≠ 0 → t ≠ 1 → ∃ s : ℝ, q t = (Γ s : ℂ))
    (hr : ∀ t : I, t ≠ 0 → t ≠ 1 → ∃ s : ℝ, r t = (Δ s : ℂ)) :
    ∃ s t : ℝ, Γ s = Δ t := by
  let a : Circle := ⟨cayleyLow ζ x, mem_sphere_zero_iff_norm.2 (norm_cayleyLow hζ x)⟩
  let b : Circle := ⟨cayleyLow ξ y, mem_sphere_zero_iff_norm.2 (norm_cayleyLow hξ y)⟩
  let c : Circle := ⟨ζ, mem_sphere_zero_iff_norm.2 hζ⟩
  let d : Circle := ⟨ξ, mem_sphere_zero_iff_norm.2 hξ⟩
  have hn (u v : Circle) (h : (u : ℂ) ≠ (v : ℂ)) : u ≠ v :=
    fun e => h (congrArg Subtype.val e)
  exact lifts_intersect_of_crossing_chords Γ Δ a b c d
    (hn _ _ hll) (hn _ _ (cayleyLow_ne hζ x)) (hn _ _ hlu) (hn _ _ hul.symm) (hn _ _ huu.symm)
    (kleinDisc_mem_openSegment_of_cayleyAt_re hζ hz hx)
    (kleinDisc_mem_openSegment_of_cayleyAt_re hξ hz hy) q r hq hr

/-- An interior meeting of two lifted axes with four distinct
endpoints forces positive geometric intersection on the marked surface. -/
theorem loopInt_ne_zero_of_intersecting_cayley_axes
    {X : Type*} [TopologicalSpace X] {A : Set X} {p : ℂ → X}
    (γ δ : C(Circle, (Aᶜ : Set X)))
    {ζ ξ : ℂ} (hζ : ‖ζ‖ = 1) (hξ : ‖ξ‖ = 1) {x y : ℝ} {z : ℂ} (hz : ‖z‖ < 1)
    (hx : (cayleyAt ζ z).re = x) (hy : (cayleyAt ξ z).re = y)
    (hll : cayleyLow ζ x ≠ cayleyLow ξ y) (hlu : cayleyLow ζ x ≠ ξ)
    (hul : ζ ≠ cayleyLow ξ y) (huu : ζ ≠ ξ)
    (hL : ∀ η : C(Circle, (Aᶜ : Set X)), γ.Homotopic η →
      ∃ Γ : C(ℝ, ball (0 : ℂ) 1), (∀ s, p (Γ s) = η (Circle.exp (2 * Real.pi * s))) ∧
        ∃ q : Path (cayleyLow ζ x) ζ, ∀ t : I, t ≠ 0 → t ≠ 1 → ∃ s : ℝ, q t = (Γ s : ℂ))
    (hR : ∀ η : C(Circle, (Aᶜ : Set X)), δ.Homotopic η →
      ∃ Γ : C(ℝ, ball (0 : ℂ) 1), (∀ s, p (Γ s) = η (Circle.exp (2 * Real.pi * s))) ∧
        ∃ q : Path (cayleyLow ξ y) ξ, ∀ t : I, t ≠ 0 → t ≠ 1 → ∃ s : ℝ, q t = (Γ s : ℂ)) :
    loopInt γ δ ≠ 0 := by
  intro hint
  obtain ⟨α, β, hα, hβ, hdisj⟩ := loopInt_eq_zero_iff_exists_disjoint.1 hint
  obtain ⟨Γ, hΓ, q, hq⟩ := hL α hα.symm
  obtain ⟨Δ, hΔ, r, hr⟩ := hR β hβ.symm
  obtain ⟨s, t, hst⟩ := lifts_intersect_of_cayley_axis_crossing Γ Δ hζ hξ hz hx hy
    hll hlu hul huu q r hq hr
  have he : α (Circle.exp (2 * Real.pi * s)) = β (Circle.exp (2 * Real.pi * t)) := by
    apply Subtype.ext
    rw [← hΓ, ← hΔ, hst]
  exact Set.disjoint_left.1 hdisj (mem_range_self _) ⟨_, he.symm⟩

/-- Two intersecting axes have disjoint endpoint pairs, or the same
endpoint pair in one of the two orders. -/
theorem endpoints_eq_or_distinct_of_intersecting_cayley_axes
    {ζ ξ : ℂ} (hζ : ‖ζ‖ = 1) (hξ : ‖ξ‖ = 1) {x y : ℝ} {z : ℂ} (hz : ‖z‖ < 1)
    (hx : (cayleyAt ζ z).re = x) (hy : (cayleyAt ξ z).re = y) :
    (cayleyLow ζ x = cayleyLow ξ y ∧ ζ = ξ) ∨
      (cayleyLow ζ x = ξ ∧ ζ = cayleyLow ξ y) ∨
      (cayleyLow ζ x ≠ cayleyLow ξ y ∧ cayleyLow ζ x ≠ ξ ∧
        ζ ≠ cayleyLow ξ y ∧ ζ ≠ ξ) := by
  have h₁ := kleinDisc_mem_openSegment_of_cayleyAt_re hζ hz hx
  have h₂ := kleinDisc_mem_openSegment_of_cayleyAt_re hξ hz hy
  have h₁' : kleinDisc z ∈ openSegment ℝ ζ (cayleyLow ζ x) := by rwa [openSegment_symm]
  have h₂' : kleinDisc z ∈ openSegment ℝ ξ (cayleyLow ξ y) := by rwa [openSegment_symm]
  have hlow₁ := norm_cayleyLow hζ x
  have hlow₂ := norm_cayleyLow hξ y
  have hlowne := cayleyLow_ne hζ x
  by_cases he₁ : cayleyLow ζ x = cayleyLow ξ y
  · exact Or.inl ⟨he₁, second_endpoint_eq_of_openSegment_intersection hlow₁ hζ hξ hlowne h₁
      (he₁.symm ▸ h₂)⟩
  by_cases he₂ : cayleyLow ζ x = ξ
  · exact Or.inr (Or.inl ⟨he₂, second_endpoint_eq_of_openSegment_intersection hlow₁ hζ hlow₂
      hlowne h₁ (he₂.symm ▸ h₂')⟩)
  by_cases he₃ : ζ = cayleyLow ξ y
  · have he := second_endpoint_eq_of_openSegment_intersection hζ hlow₁ hξ hlowne.symm
      h₁' (he₃.symm ▸ h₂)
    exact False.elim (he₂ he)
  by_cases he₄ : ζ = ξ
  · have he := second_endpoint_eq_of_openSegment_intersection hζ hlow₁ hlow₂ hlowne.symm
      h₁' (he₄.symm ▸ h₂')
    exact False.elim (he₁ he)
  exact Or.inr (Or.inr ⟨he₁, he₂, he₃, he₄⟩)

end Thurston

