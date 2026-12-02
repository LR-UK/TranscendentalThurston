module

public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Analysis.Normed.Module.Convex
public import Thurston.Cylinder.LeafLoop

@[expose] public section

/-! # Bounded flat times force the endpoint into the covering locus (ANSWER Q0014)

Case (e) of the length clause, bi-infinite leaf with bounded flat times. Let `V ⊆ Y` carry a
covering `π : V → X` (the composite covering over the complement of the marks and zeros of `q`),
let `γ` be continuous on `[s, t]` with `γ [s, t) ⊆ V`, and suppose `π ∘ γ = c ∘ θ` on `[s, t)` for a
continuous downstairs trajectory `c : ℝ → X` and continuous bounded flat times `θ`. Then
`γ t ∈ V`: lift `c` to `c̃ : ℝ → V` through `γ s`; by uniqueness of lifts `γ = c̃ ∘ θ` on `[s, t)`,
so `γ [s, t)` lies in the compact set `c̃ [a, b] ⊆ V`, which is closed in `Y`.

The times need not converge, and no continuity of the projection at `γ t` is used.

* `exists_lift_of_bounded`, `mem_of_bounded_lift`.
* `IsLeafPath.comp`, `leaf_lift_Icc` (flat times on compact subintervals, prescribed start).
* `notMem_s26v_E_of_leaf`, `mem_s26v_E_of_leaf` (trajectory uniqueness along leaf paths).
* `overSet`, `overMap`, `IsCoveringMap.overMap` (restriction of a covering over a subset of the base).
-/

open Set Filter Topology LiZhongQC
open scoped Manifold ContDiff

namespace Thurston

instance : SimplyConnectedSpace ℝ := SimplyConnectedSpace.ofContractible ℝ

/-- **Bounded flat times force the endpoint into the covering locus**, over a point of the
trajectory at a time in `[a, b]`. The flat times are given on each compact subinterval `[s, r]`,
`r < t`, all based at the same time `θ₀` (ANSWER Q0014); they need not be compatible. -/
theorem exists_lift_of_bounded {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {V : Set Y} {π : V → X} (cov : IsCoveringMap π) {γ : ℝ → Y} {s t : ℝ} (hst : s < t)
    (hγ : ContinuousOn γ (Icc s t)) (hγV : ∀ r ∈ Ico s t, γ r ∈ V) {c : ℝ → X}
    (hc : Continuous c) {θ₀ a b : ℝ}
    (hθ : ∀ r (hr : r ∈ Ico s t), ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc s r) ∧ θ s = θ₀ ∧
      ∀ u (hu : u ∈ Icc s r), π ⟨γ u, hγV u ⟨hu.1, hu.2.trans_lt hr.2⟩⟩ = c (θ u) ∧
        θ u ∈ Icc a b) :
    ∃ v : V, (v : Y) = γ t ∧ ∃ u ∈ Icc a b, π v = c u := by
  have hs : s ∈ Ico s t := ⟨le_rfl, hst⟩
  have hπs : π ⟨γ s, hγV s hs⟩ = c θ₀ := by
    obtain ⟨θ, -, hθs, hθ⟩ := hθ s hs
    rw [← hθs]
    exact (hθ s ⟨le_rfl, le_rfl⟩).1
  -- the global lift of `c` through `γ s`
  obtain ⟨C, ⟨hC0, hCl⟩, -⟩ := cov.existsUnique_continuousMap_lifts ⟨c, hc⟩ θ₀
    ⟨γ s, hγV s hs⟩ hπs
  -- on each `[s, r]`, uniqueness of lifts
  have hpt : ∀ r (hr : r ∈ Ico s t), ∃ u ∈ Icc a b, C u = ⟨γ r, hγV r hr⟩ := by
    intro r hr
    obtain ⟨θ, hθc, hθs, hθ⟩ := hθ r hr
    have : PreconnectedSpace (Icc s r) :=
      isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
    have hsub : Icc s r ⊆ Ico s t := fun u hu => ⟨hu.1, hu.2.trans_lt hr.2⟩
    let g₁ : Icc s r → V := fun u => ⟨γ u, hγV u (hsub u.2)⟩
    let g₂ : Icc s r → V := fun u => C (θ u)
    have hg₁ : Continuous g₁ := by
      refine Continuous.subtype_mk ?_ _
      exact (hγ.mono (hsub.trans Ico_subset_Icc_self)).domRestrict
    have hg₂ : Continuous g₂ := C.continuous.comp hθc.domRestrict
    have hsr : s ∈ Icc s r := ⟨le_rfl, hr.1⟩
    have heq : g₁ = g₂ := by
      refine cov.eq_of_comp_eq hg₁ hg₂ ?_ ⟨s, hsr⟩ ?_
      · funext u
        show π ⟨γ u, _⟩ = (π ∘ C) (θ u)
        rw [hCl]
        exact (hθ u u.2).1
      · show (⟨γ s, _⟩ : V) = C (θ s)
        rw [hθs, hC0]
    have hrr : r ∈ Icc s r := ⟨hr.1, le_rfl⟩
    exact ⟨θ r, (hθ r hrr).2, (congrFun heq ⟨r, hrr⟩).symm⟩
  -- the compact image
  set K : Set Y := Subtype.val '' (C '' Icc a b)
  have hK : IsCompact K :=
    ((isCompact_Icc.image C.continuous)).image continuous_subtype_val
  have hsub : γ '' Ico s t ⊆ K := by
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨u, hu, hCu⟩ := hpt r hr
    exact ⟨C u, ⟨u, hu, rfl⟩, by rw [hCu]⟩
  have hcl : γ t ∈ closure (γ '' Ico s t) := by
    have ht : t ∈ closure (Ico s t) := by
      rw [closure_Ico hst.ne]; exact right_mem_Icc.2 hst.le
    exact ((hγ t (right_mem_Icc.2 hst.le)).mono Ico_subset_Icc_self).mem_closure_image ht
  obtain ⟨v, ⟨u, hu, hCu⟩, hv⟩ := closure_minimal hsub hK.isClosed hcl
  refine ⟨v, hv, u, hu, ?_⟩
  rw [← hCu]
  exact congrFun hCl u

/-- **Bounded flat times force the endpoint into the covering locus.** -/
theorem mem_of_bounded_lift {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {V : Set Y} {π : V → X} (cov : IsCoveringMap π) {γ : ℝ → Y} {s t : ℝ} (hst : s < t)
    (hγ : ContinuousOn γ (Icc s t)) (hγV : ∀ r ∈ Ico s t, γ r ∈ V) {c : ℝ → X}
    (hc : Continuous c) {θ : ℝ → ℝ} (hθ : ContinuousOn θ (Ico s t))
    (hproj : ∀ r (hr : r ∈ Ico s t), π ⟨γ r, hγV r hr⟩ = c (θ r)) {a b : ℝ}
    (hθab : ∀ r ∈ Ico s t, θ r ∈ Icc a b) : γ t ∈ V := by
  obtain ⟨v, hv, -⟩ := exists_lift_of_bounded (θ₀ := θ s) (a := a) (b := b) cov hst hγ hγV hc
    fun r hr => ⟨θ, hθ.mono fun u hu => ⟨hu.1, hu.2.trans_lt hr.2⟩, rfl, fun u hu =>
      ⟨hproj u ⟨hu.1, hu.2.trans_lt hr.2⟩, hθab u ⟨hu.1, hu.2.trans_lt hr.2⟩⟩⟩
  rw [← hv]
  exact v.2


section LeafLift

variable {S₀ : Type*} [TopologicalSpace S₀] [ChartedSpace ℂ S₀]

/-- Leaf paths are stable under continuous reparametrisation. -/
theorem IsLeafPath.comp {q : S₀ → ℂ → ℂ} {γ : ℝ → S₀} (h : IsLeafPath q γ) {φ : ℝ → ℝ}
    (hφ : Continuous φ) : IsLeafPath q (γ ∘ φ) := fun u => by
  obtain ⟨B, Z, hB, hc, hev⟩ := h (φ u)
  exact ⟨B, Z, hB, hc, (hφ.tendsto u).eventually hev⟩

/-- **Lifting a leaf path through a trajectory on `[s, r]`** (the clamped path is a leaf path). The
flat times start at the prescribed time `t₀`. -/
theorem leaf_lift_Icc [T2Space S₀] [IsManifold 𝓘(ℂ) ω S₀] {q : S₀ → ℂ → ℂ}
    (hq : IsHolQuadDiff q) {η : ℝ → S₀} {s r : ℝ} (hsr : s ≤ r) (hηc : ContinuousOn η (Icc s r))
    (hη : IsLeafPath q (fun u => η (projIcc s r hsr u))) {c : ℝ → S₀}
    (hc : ∀ t, s26v_IsTrajAt q c t) {t₀ : ℝ} (h0 : c t₀ = η s) :
    ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc s r) ∧ θ s = t₀ ∧ ∀ u ∈ Icc s r, c (θ u) = η u := by
  rcases hsr.eq_or_lt with rfl | hlt
  · refine ⟨fun _ => t₀, continuousOn_const, rfl, fun u hu => ?_⟩
    rw [show u = s from le_antisymm hu.2 hu.1]
    exact h0
  set φ : ℝ → ℝ := fun v => s + v * (r - s) with hφdef
  have hφ : Continuous φ := by fun_prop
  have hP : Continuous fun u => (projIcc s r hsr u : ℝ) :=
    continuous_subtype_val.comp continuous_projIcc
  have hγ'c : Continuous ((fun u => η (projIcc s r hsr u)) ∘ φ) :=
    (hηc.comp_continuous hP fun u => (projIcc s r hsr u).2).comp hφ
  have h0' : c t₀ = ((fun u => η (projIcc s r hsr u)) ∘ φ) 0 := by
    show c t₀ = η (projIcc s r hsr (s + 0 * (r - s)) : ℝ)
    rw [zero_mul, add_zero, projIcc_left]
    exact h0
  obtain ⟨θ', hθ'c, hθ'0, hθ'⟩ := leaf_lift hq hγ'c (hη.comp hφ) hc h0'
  have hrs : 0 < r - s := sub_pos.2 hlt
  have hψ : Continuous fun u : ℝ => (u - s) / (r - s) := by fun_prop
  have hmaps : MapsTo (fun u : ℝ => (u - s) / (r - s)) (Icc s r) (Icc 0 1) := fun u hu =>
    ⟨div_nonneg (sub_nonneg.2 hu.1) hrs.le, (div_le_one hrs).2 (by linarith [hu.2])⟩
  refine ⟨fun u => θ' ((u - s) / (r - s)), hθ'c.comp hψ.continuousOn hmaps, ?_, fun u hu => ?_⟩
  · show θ' ((s - s) / (r - s)) = t₀
    rw [sub_self, zero_div, hθ'0]
  · rw [hθ' _ (hmaps hu)]
    show η (projIcc s r hsr (s + (u - s) / (r - s) * (r - s)) : ℝ) = η u
    rw [div_mul_cancel₀ _ hrs.ne', add_sub_cancel, projIcc_of_mem hsr hu]


/-- **Trajectory uniqueness along a leaf path** (critical-leaf branch of case (e), ANSWER Q0014):
if a leaf path on `[s, r]` starts on a bi-infinite trajectory, then it never meets the critical
set. Contrapositive: a leaf path through a critical point lies in the critical set. -/
theorem notMem_s26v_E_of_leaf [T2Space S₀] [IsManifold 𝓘(ℂ) ω S₀] {q : S₀ → ℂ → ℂ}
    (hq : IsHolQuadDiff q) {η : ℝ → S₀} {s r : ℝ} (hsr : s ≤ r)
    (hηc : ContinuousOn η (Icc s r)) (hη : IsLeafPath q (fun u => η (projIcc s r hsr u)))
    (hs : η s ∉ s26v_E q) : ∀ u ∈ Icc s r, η u ∉ s26v_E q := by
  have hs' : ∃ c : C(ℝ, S₀), s26v_IsTraj q c ∧ c 0 = η s := not_not.1 hs
  obtain ⟨c, hc, hc0⟩ := hs'
  obtain ⟨θ, -, -, hθ⟩ := leaf_lift_Icc hq hsr hηc hη (c := c) hc hc0
  intro u hu hE
  refine hE ⟨⟨fun t => c (t + θ u), by fun_prop⟩, fun t => s26v_trajAt_shift (hc (t + θ u)), ?_⟩
  show c (0 + θ u) = η u
  rw [zero_add, hθ u hu]

/-- Contrapositive form: a leaf path through a critical point is critical throughout. -/
theorem mem_s26v_E_of_leaf [T2Space S₀] [IsManifold 𝓘(ℂ) ω S₀] {q : S₀ → ℂ → ℂ}
    (hq : IsHolQuadDiff q) {η : ℝ → S₀} {s r : ℝ} (hsr : s ≤ r)
    (hηc : ContinuousOn η (Icc s r)) (hη : IsLeafPath q (fun u => η (projIcc s r hsr u)))
    {u : ℝ} (hu : u ∈ Icc s r) (hE : η u ∈ s26v_E q) : η s ∈ s26v_E q := by
  by_contra hs
  exact notMem_s26v_E_of_leaf hq hsr hηc hη hs u hu hE
end LeafLift

section Over

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {V : Set Y}

/-- The points of `V ⊆ Y` over `W ⊆ X`, as a subset of the ambient space. -/
def overSet (π : V → X) (W : Set X) : Set Y := {y | ∃ h : y ∈ V, π ⟨y, h⟩ ∈ W}

/-- The restriction of `π` to the points over `W`. -/
def overMap (π : V → X) (W : Set X) : overSet π W → W := fun y => ⟨π ⟨y.1, y.2.1⟩, y.2.2⟩

/-- **A covering restricts to a covering over any subset of the base** (as a map from a subset
of the ambient space; e.g. the composite covering over the nonzero locus of `q`). -/
theorem IsCoveringMap.overMap {π : V → X} (cov : IsCoveringMap π) (W : Set X) :
    IsCoveringMap (Thurston.overMap π W) := by
  let e : overSet π W ≃ₜ (π ⁻¹' W) :=
    { toFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
      invFun := fun v => ⟨v.1.1, v.1.2, v.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  exact (cov.restrictPreimage W).comp_homeomorph e

end Over
end Thurston
