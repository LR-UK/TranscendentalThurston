module

public import Thurston.Topology.RoundBand
public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

@[expose] public section

/-! # The interior and boundary of an embedded round band -/

open Set Metric Topology LiZhongQC

namespace Thurston

/-- The interior of the closed radial band is the open annulus. -/
theorem interior_closed_round_band {r R : ℝ} (hr : 0 < r) (h : r < R) :
    interior {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ R} = annulus r R := by
  have he : {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ R} = closedBall 0 R ∩ (ball 0 r)ᶜ := by
    ext z
    simp [mem_closedBall_zero_iff, mem_ball_zero_iff, and_comm]
  rw [he, interior_inter, interior_closedBall _ (hr.trans h).ne', interior_compl,
    closure_ball _ hr.ne']
  ext z
  simp [annulus, mem_ball_zero_iff, mem_closedBall_zero_iff, and_comm]

/-- For a compact embedded set in a surface, taking the interior
commutes with the embedding. -/
theorem interior_image_of_compact_embedding
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    {f : ℂ → X} {K : Set ℂ} (hK : IsCompact K) (hc : ContinuousOn f K)
    (hi : InjOn f K) : interior (f '' K) = f '' interior K := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let e : K ≃ (f '' K) := Equiv.ofBijective (fun z : K => ⟨f z, ⟨z, z.2, rfl⟩⟩)
    ⟨fun x y he => Subtype.ext (hi x.2 y.2 (congrArg Subtype.val he)),
      fun y => by obtain ⟨z, hz, he⟩ := y.2; exact ⟨⟨z, hz⟩, Subtype.ext he⟩⟩
  have he : Continuous e := (continuousOn_iff_continuous_domRestrict.mp hc).subtype_mk _
  let φ := he.homeoOfEquivCompactToT2
  refine subset_antisymm ?_ ?_
  · intro y hy
    let b : f '' K := ⟨y, interior_subset hy⟩
    let z := φ.symm b
    have heq : φ z = b := φ.apply_symm_apply b
    have hz : (z : ℂ) ∈ interior K := (φ.coe_apply_mem_interior_iff (E := ℂ) (F := ℂ) rfl z).mp
      (by rw [heq]; exact hy)
    exact ⟨z, hz, congrArg Subtype.val heq⟩
  · rintro y ⟨z, hz, rfl⟩
    let a : K := ⟨z, interior_subset hz⟩
    exact (φ.coe_apply_mem_interior_iff (E := ℂ) (F := ℂ) rfl a).mpr hz

/-- A band embedded in a surface has exactly the two radial
boundary components and is the closure of its interior. -/
theorem embedded_round_band_geometry
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    {f : ℂ → X} {r R : ℝ} (hr : 0 < r) (h : r < R)
    (hc : ContinuousOn f {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ R})
    (hi : InjOn f {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ R}) :
    let K := f '' {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ R}
    IsClosed K ∧ interior K = f '' annulus r R ∧
      K = closure (interior K) ∧ frontier K = f '' sphere 0 r ∪ f '' sphere 0 R := by
  intro K
  let B : Set ℂ := {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ R}
  have hB : IsCompact B :=
    (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset
      (isClosed_Icc.preimage continuous_norm) (fun _ hz => mem_closedBall_zero_iff.mpr hz.2)
  have hK : IsClosed K := (hB.image_of_continuousOn hc).isClosed
  have hInt : interior K = f '' annulus r R := by
    rw [interior_image_of_compact_embedding hB hc hi, interior_closed_round_band hr h]
  have hCl : K = closure (interior K) := by
    rw [hInt]
    refine subset_antisymm ?_ (closure_minimal ?_ hK)
    · change f '' {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ R} ⊆ _
      rw [← closure_round_annulus hr h] at hc ⊢
      exact hc.image_closure
    · exact image_mono (fun _ hz => ⟨hz.1.le, hz.2.le⟩)
  have hFront : frontier K = f '' sphere 0 r ∪ f '' sphere 0 R := by
    rw [frontier, hK.closure_eq, hInt]
    ext y
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hout⟩
      rcases hz.1.eq_or_lt with h₁ | h₁
      · exact Or.inl ⟨z, mem_sphere_zero_iff_norm.mpr h₁.symm, rfl⟩
      rcases hz.2.eq_or_lt with h₂ | h₂
      · exact Or.inr ⟨z, mem_sphere_zero_iff_norm.mpr h₂, rfl⟩
      exact (hout ⟨z, ⟨h₁, h₂⟩, rfl⟩).elim
    · rintro (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
      · have he := mem_sphere_zero_iff_norm.mp hz
        have hzB : z ∈ B := ⟨he.ge, he.le.trans h.le⟩
        refine ⟨⟨z, hzB, rfl⟩, ?_⟩
        rintro ⟨w, hw, hew⟩
        have := hi ⟨hw.1.le, hw.2.le⟩ hzB hew
        exact hw.1.ne (this.symm ▸ he.symm)
      · have he := mem_sphere_zero_iff_norm.mp hz
        have hzB : z ∈ B := ⟨h.le.trans he.ge, he.le⟩
        refine ⟨⟨z, hzB, rfl⟩, ?_⟩
        rintro ⟨w, hw, hew⟩
        have := hi ⟨hw.1.le, hw.2.le⟩ hzB hew
        exact hw.2.ne (this.symm ▸ he)
  exact ⟨hK, hInt, hCl, hFront⟩

end Thurston

